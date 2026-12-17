#!/usr/bin/env python3
"""Tests for ARMv8.2-A NEON @llvm.aarch64.neon.{sdot,udot}.* lowering."""

from concurrent.futures import ThreadPoolExecutor
import csv
import os
import platform
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "dot.tsv")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
HAS_CHECKER = os.path.isfile(PAIR_CHECKER)
REQUIRE_CHECKER = os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1"
CLANG = "/usr/bin/clang"
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'

WIDTH_SPECS = {
    "v4i32_v16i8": ("v4i32.v16i8", 4, 16),
    "v2i32_v8i8": ("v2i32.v8i8", 2, 8),
}


def run(cmd):
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def const_i8_vec_values(n_bytes):
    # Include signed/unsigned boundary values: -128 (0x80), 127 (0x7f), 255 (0xff), 0, etc.
    base = [0x80, 0x7F, 0xFF, 0x00, 0x80, 0x80, 0x80, 0x80,
            0xFF, 0xFF, 0xFF, 0xFF, 0x01, 0x7E, 0x81, 0xFE]
    return base[:n_bytes]


def const_i8_vec_literal(vals):
    return "<" + ", ".join(f"i8 {v}" for v in vals) + ">"


def build_pict_pair(op, width_name, arg_kind, noundef):
    suffix, out_lanes, in_lanes = WIDTH_SPECS[width_name]
    acc_bytes = out_lanes * 4
    in_bytes = in_lanes
    acc_ty = f"<{out_lanes} x i32>"
    in_ty = f"<{in_lanes} x i8>"
    ret_bits = out_lanes * 32
    ret_ty = f"i{ret_bits}"
    ext_op = "sext" if op == "sdot" else "zext"
    callee = f"@llvm.aarch64.neon.{op}.{suffix}"

    nd_acc = "noundef " if noundef in ("acc", "all") else ""
    nd_a = "noundef " if noundef in ("a", "all") else ""
    nd_b = "noundef " if noundef in ("b", "all") else ""

    # Input buffer layout:
    # - acc at [0, acc_bytes) (unless zero_acc)
    # - a at [a_off, a_off + in_bytes)
    # - b at [b_off, b_off + in_bytes) (when all_param or poison_b)
    off = 0
    if arg_kind == "zero_acc":
        acc_off = None
    else:
        acc_off = off
        off += acc_bytes

    a_off = off
    off += in_bytes

    if arg_kind in ("all_param", "poison_b"):
        b_off = off
        off += in_bytes
    else:
        b_off = None
    total_bytes = off

    const_b_vals = const_i8_vec_values(in_lanes)

    # LHS using @llvm.aarch64.neon.{sdot,udot}.*
    lhs = [
        f"declare {acc_ty} {callee}({acc_ty}, {in_ty}, {in_ty})",
        f"define {ret_ty} @lhs(ptr %p) {{",
    ]
    if acc_off is None:
        acc_ref = "zeroinitializer"
    else:
        lhs.append(f"  %acc0 = load {acc_ty}, ptr %p, align 1")
        acc_ref = "%acc0"

    if a_off == 0:
        lhs.append(f"  %a0 = load {in_ty}, ptr %p, align 1")
    else:
        lhs.append(f"  %pa = getelementptr inbounds i8, ptr %p, i64 {a_off}")
        lhs.append(f"  %a0 = load {in_ty}, ptr %pa, align 1")
    a_ref = "%a0"

    if b_off is not None:
        lhs.append(f"  %pb = getelementptr inbounds i8, ptr %p, i64 {b_off}")
        lhs.append(f"  %b0 = load {in_ty}, ptr %pb, align 1")
        b_ref = "%b0"
    elif arg_kind == "const_b":
        b_ref = const_i8_vec_literal(const_b_vals)
    else:  # same_ab, zero_acc, poison_acc, poison_a
        b_ref = "%a0"

    is_poison_case = arg_kind in ("poison_acc", "poison_a", "poison_b")
    if arg_kind == "poison_acc":
        lhs += [
            "  %trig = load i32, ptr %p, align 1",
            "  %is_p = icmp eq i32 %trig, -1",
            "  %sh_amt = select i1 %is_p, i32 32, i32 0",
            "  %p0 = shl i32 %trig, %sh_amt",
            f"  %acc_p = insertelement {acc_ty} %acc0, i32 %p0, i32 0",
        ]
        acc_ref = "%acc_p"
    elif arg_kind == "poison_a":
        lhs += [
            f"  %pa0 = getelementptr inbounds i8, ptr %p, i64 {a_off}",
            "  %trig = load i8, ptr %pa0, align 1",
            "  %is_p = icmp eq i8 %trig, -1",
            "  %sh_amt = select i1 %is_p, i8 8, i8 0",
            "  %p0 = shl i8 %trig, %sh_amt",
            f"  %a_p = insertelement {in_ty} %a0, i8 %p0, i32 0",
        ]
        a_ref = "%a_p"
    elif arg_kind == "poison_b":
        lhs += [
            f"  %pb0 = getelementptr inbounds i8, ptr %p, i64 {b_off}",
            "  %trig = load i8, ptr %pb0, align 1",
            "  %is_p = icmp eq i8 %trig, -1",
            "  %sh_amt = select i1 %is_p, i8 8, i8 0",
            "  %p0 = shl i8 %trig, %sh_amt",
            f"  %b_p = insertelement {in_ty} %b0, i8 %p0, i32 0",
        ]
        b_ref = "%b_p"

    lhs.append(
        f"  %r = call {acc_ty} {callee}({acc_ty} {nd_acc}{acc_ref}, {in_ty} {nd_a}{a_ref}, {in_ty} {nd_b}{b_ref})"
    )
    if is_poison_case:
        lhs += [
            f"  %rv = bitcast {acc_ty} %r to {ret_ty}",
            f"  %out = select i1 %is_p, {ret_ty} 0, {ret_ty} %rv",
            f"  ret {ret_ty} %out",
            "}",
        ]
    else:
        lhs += [
            f"  %out = bitcast {acc_ty} %r to {ret_ty}",
            f"  ret {ret_ty} %out",
            "}",
        ]

    # Independent scalar reference RHS (pure i32 arithmetic, no i16 shortcut, no bitcast-split).
    rhs = [f"define {ret_ty} @rhs(ptr %p) {{"]

    def load_byte(prefix, byte_off, idx):
        reg = f"%{prefix}_{idx}"
        if byte_off == 0:
            rhs.append(f"  {reg} = load i8, ptr %p, align 1")
        else:
            rhs.append(f"  %{prefix}_p_{idx} = getelementptr inbounds i8, ptr %p, i64 {byte_off}")
            rhs.append(f"  {reg} = load i8, ptr %{prefix}_p_{idx}, align 1")
        return reg

    def load_i32(prefix, byte_off, idx):
        reg = f"%{prefix}_{idx}"
        if byte_off == 0:
            rhs.append(f"  {reg} = load i32, ptr %p, align 1")
        else:
            rhs.append(f"  %{prefix}_p_{idx} = getelementptr inbounds i8, ptr %p, i64 {byte_off}")
            rhs.append(f"  {reg} = load i32, ptr %{prefix}_p_{idx}, align 1")
        return reg

    packed = None
    for k in range(out_lanes):
        if acc_off is None:
            cur = "0"
        else:
            cur = load_i32("acc", acc_off + 4 * k, k)
        for j in range(4):
            idx = 4 * k + j
            ai = load_byte("a", a_off + idx, idx)
            rhs.append(f"  %ea_{idx} = {ext_op} i8 {ai} to i32")
            if b_off is not None:
                bi = load_byte("b", b_off + idx, idx)
                rhs.append(f"  %eb_{idx} = {ext_op} i8 {bi} to i32")
                eb_ref = f"%eb_{idx}"
            elif arg_kind == "const_b":
                v = const_b_vals[idx]
                if op == "sdot" and v >= 128:
                    v -= 256
                eb_ref = str(v)
            else:
                eb_ref = f"%ea_{idx}"
            rhs.append(f"  %prod_{idx} = mul i32 %ea_{idx}, {eb_ref}")
            rhs.append(f"  %sum_{k}_{j} = add i32 {cur}, %prod_{idx}")
            cur = f"%sum_{k}_{j}"

        rhs.append(f"  %lane_w_{k} = zext i32 {cur} to {ret_ty}")
        if k == 0:
            packed = f"%lane_w_0"
        else:
            rhs.append(f"  %lane_sh_{k} = shl {ret_ty} %lane_w_{k}, {k * 32}")
            rhs.append(f"  %pack_{k} = or {ret_ty} {packed}, %lane_sh_{k}")
            packed = f"%pack_{k}"

    if arg_kind == "poison_acc":
        rhs += [
            "  %trig = load i32, ptr %p, align 1",
            "  %is_p = icmp eq i32 %trig, -1",
            f"  %out = select i1 %is_p, {ret_ty} 0, {ret_ty} {packed}",
            f"  ret {ret_ty} %out",
            "}",
        ]
    elif arg_kind == "poison_a":
        rhs += [
            f"  %pa0 = getelementptr inbounds i8, ptr %p, i64 {a_off}",
            "  %trig = load i8, ptr %pa0, align 1",
            "  %is_p = icmp eq i8 %trig, -1",
            f"  %out = select i1 %is_p, {ret_ty} 0, {ret_ty} {packed}",
            f"  ret {ret_ty} %out",
            "}",
        ]
    elif arg_kind == "poison_b":
        rhs += [
            f"  %pb0 = getelementptr inbounds i8, ptr %p, i64 {b_off}",
            "  %trig = load i8, ptr %pb0, align 1",
            "  %is_p = icmp eq i8 %trig, -1",
            f"  %out = select i1 %is_p, {ret_ty} 0, {ret_ty} {packed}",
            f"  ret {ret_ty} %out",
            "}",
        ]
    else:
        rhs += [f"  ret {ret_ty} {packed}", "}"]

    expect_equal = True
    if arg_kind == "poison_acc" and noundef in ("acc", "all"):
        expect_equal = False
    elif arg_kind == "poison_a" and noundef in ("a", "all"):
        expect_equal = False
    elif arg_kind == "poison_b" and noundef in ("b", "all"):
        expect_equal = False

    return DL + "\n".join(lhs) + "\n", DL + "\n".join(rhs) + "\n", total_bytes, expect_equal


def verify_pair(td, name, lhs_ir, rhs_ir, nbytes, path, expect_equal, smt_expected=None):
    a_ll = os.path.join(td, f"{name}_a.ll")
    b_ll = os.path.join(td, f"{name}_b.ll")
    with open(a_ll, "w") as f:
        f.write(lhs_ir)
    with open(b_ll, "w") as f:
        f.write(rhs_ir)

    if path == "checked":
        if not HAS_CHECKER:
            if REQUIRE_CHECKER:
                raise AssertionError(f"{name}: pair-checker missing with PEQUIV_REQUIRE_CHECKER=1")
            path = "smt"
        else:
            r = run([CHECK_PAIR, a_ll, "lhs", b_ll, "rhs", str(nbytes), "8"])
            expected = "Equal (checked)" if expect_equal else "NotEqual (replayed)"
            if expected not in r.stdout:
                raise AssertionError(
                    f"{name} (checked): expected '{expected}', rc={r.returncode}\n"
                    f"stdout:\n{r.stdout}\nstderr:\n{r.stderr}"
                )
            return

    r = run([CHECK_SMT, "--a", a_ll, "lhs", "--b", b_ll, "rhs", "--bytes", str(nbytes)])
    if expect_equal:
        if r.returncode != 0 or "OracleEqual" not in r.stdout:
            raise AssertionError(
                f"{name} (smt): expected OracleEqual (rc=0), got rc={r.returncode}\n"
                f"stdout:\n{r.stdout}\nstderr:\n{r.stderr}"
            )
    else:
        want = smt_expected or "UndefinedA"
        if r.returncode != 1 or f"verdict: {want}" not in r.stdout:
            raise AssertionError(
                f"{name} (smt): expected 'verdict: {want}' (rc=1), got rc={r.returncode}\n"
                f"stdout:\n{r.stdout}\nstderr:\n{r.stderr}"
            )


def test_pict_matrix(td):
    with open(PICT_TSV, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) >= 18, f"expected >= 18 PICT rows, got {len(rows)}"

    def run_row(item):
        i, row = item
        op = row["OP"]
        w = row["WIDTH"]
        ak = row["ARG_KIND"]
        nd = row["NOUNDEF"]
        path = row["PATH"]
        name = f"pict_{i:02d}_{op}_{w}_{ak}_{nd}_{path}"
        lhs_ir, rhs_ir, nbytes, expect_eq = build_pict_pair(op, w, ak, nd)
        verify_pair(td, name, lhs_ir, rhs_ir, nbytes, path, expect_eq)

    workers = min(8, os.cpu_count() or 1)
    with ThreadPoolExecutor(max_workers=workers) as ex:
        list(ex.map(run_row, enumerate(rows)))
    print(f"  PICT matrix: {len(rows)} cases OK")


def test_sdot_vs_udot_not_equal(td):
    lhs = DL + """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 16
  %b = load <16 x i8>, ptr %pb, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %b)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""
    rhs = DL + """
declare <4 x i32> @llvm.aarch64.neon.udot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i128 @rhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 16
  %b = load <16 x i8>, ptr %pb, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.udot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %b)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""
    verify_pair(td, "sdot_vs_udot_smt", lhs, rhs, 32, "smt", False, smt_expected="NotEqual")
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "sdot_vs_udot_chk", lhs, rhs, 32, "checked", False)
    print("  sdot vs udot NotEqual: OK")


def test_boundary_overflow_and_wrap(td):
    # Verify:
    # 1. sdot(-128, -128) * 4 = +65536 (exceeds i16 signed max 32767 -> verifies i32 accumulation)
    # 2. udot(255, 255) * 4 = +260100 (exceeds i16 unsigned max 65535 -> verifies i32 accumulation)
    # 3. acc = 0x7fffffff + 65536 wraps cleanly mod 2^32 (no nsw/nuw poison).
    lhs_sdot = DL + """
declare <2 x i32> @llvm.aarch64.neon.sdot.v2i32.v8i8(<2 x i32>, <8 x i8>, <8 x i8>)
define i64 @lhs(ptr %p) {
  %r = call <2 x i32> @llvm.aarch64.neon.sdot.v2i32.v8i8(<2 x i32> <i32 2147483647, i32 0>, <8 x i8> <i8 -128, i8 -128, i8 -128, i8 -128, i8 -128, i8 127, i8 -128, i8 127>, <8 x i8> <i8 -128, i8 -128, i8 -128, i8 -128, i8 127, i8 -128, i8 127, i8 -128>)
  %out = bitcast <2 x i32> %r to i64
  ret i64 %out
}
"""
    # lane 0: (0x7fffffff + 4 * 16384) mod 2^32 = 0x8000ffff
    # lane 1: (0 + 4 * (-16256)) mod 2^32 = -65024 = 0xffff0200
    expected_sdot = (0xFFFF0200 << 32) | 0x8000FFFF
    rhs_sdot = DL + f"""
define i64 @rhs(ptr %p) {{
  ret i64 {expected_sdot}
}}
"""
    verify_pair(td, "boundary_sdot_smt", lhs_sdot, rhs_sdot, 1, "smt", True)
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "boundary_sdot_chk", lhs_sdot, rhs_sdot, 1, "checked", True)

    lhs_udot = DL + """
declare <2 x i32> @llvm.aarch64.neon.udot.v2i32.v8i8(<2 x i32>, <8 x i8>, <8 x i8>)
define i64 @lhs(ptr %p) {
  %r = call <2 x i32> @llvm.aarch64.neon.udot.v2i32.v8i8(<2 x i32> <i32 -1, i32 0>, <8 x i8> <i8 -1, i8 -1, i8 -1, i8 -1, i8 -1, i8 1, i8 0, i8 -128>, <8 x i8> <i8 -1, i8 -1, i8 -1, i8 -1, i8 -1, i8 -1, i8 -1, i8 2>)
  %out = bitcast <2 x i32> %r to i64
  ret i64 %out
}
"""
    # lane 0: (0xffffffff + 4 * 65025) mod 2^32 = 260099 = 0x0003f803
    # lane 1: 255*255 + 1*255 + 0*255 + 128*2 = 65025 + 255 + 0 + 256 = 65536 = 0x00010000
    expected_udot = (0x00010000 << 32) | 0x0003F803
    rhs_udot = DL + f"""
define i64 @rhs(ptr %p) {{
  ret i64 {expected_udot}
}}
"""
    verify_pair(td, "boundary_udot_smt", lhs_udot, rhs_udot, 1, "smt", True)
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "boundary_udot_chk", lhs_udot, rhs_udot, 1, "checked", True)
    print("  boundary overflow & wrap-around: OK")


def test_lane_independent_poison(td):
    # Poison in input byte 4 (belongs to output lane 1) must NOT poison output lane 0
    # in the F* lane-wise semantics (`bitcast <16 x i8> -> <4 x i32>` keeps 4-byte groups independent).
    # Use vector `shl` (lane-wise poison) + vector `select` (lane-wise selection) so neither
    # insertelement nor extractelement widens through a single scalar i128.
    lhs_lane0 = DL + """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a0 = load <16 x i8>, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 16
  %b0 = load <16 x i8>, ptr %pb, align 1
  %a_p = shl <16 x i8> %a0, <i8 0, i8 0, i8 0, i8 0, i8 8, i8 0, i8 0, i8 0, i8 0, i8 0, i8 0, i8 0, i8 0, i8 0, i8 0, i8 0>
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a_p, <16 x i8> %b0)
  %kept = select <4 x i1> <i1 true, i1 false, i1 false, i1 false>, <4 x i32> %r, <4 x i32> zeroinitializer
  %out = bitcast <4 x i32> %kept to i128
  ret i128 %out
}
"""
    # Independent scalar reference for lane 0 (bytes 0..3 of a and b, no dot intrinsic).
    rhs_lane0 = DL + """
define i128 @rhs(ptr %p) {
  %a0 = load i8, ptr %p, align 1
  %pa1 = getelementptr inbounds i8, ptr %p, i64 1
  %a1 = load i8, ptr %pa1, align 1
  %pa2 = getelementptr inbounds i8, ptr %p, i64 2
  %a2 = load i8, ptr %pa2, align 1
  %pa3 = getelementptr inbounds i8, ptr %p, i64 3
  %a3 = load i8, ptr %pa3, align 1
  %pb0 = getelementptr inbounds i8, ptr %p, i64 16
  %b0 = load i8, ptr %pb0, align 1
  %pb1 = getelementptr inbounds i8, ptr %p, i64 17
  %b1 = load i8, ptr %pb1, align 1
  %pb2 = getelementptr inbounds i8, ptr %p, i64 18
  %b2 = load i8, ptr %pb2, align 1
  %pb3 = getelementptr inbounds i8, ptr %p, i64 19
  %b3 = load i8, ptr %pb3, align 1
  %ea0 = sext i8 %a0 to i32
  %eb0 = sext i8 %b0 to i32
  %p0 = mul i32 %ea0, %eb0
  %ea1 = sext i8 %a1 to i32
  %eb1 = sext i8 %b1 to i32
  %p1 = mul i32 %ea1, %eb1
  %s1 = add i32 %p0, %p1
  %ea2 = sext i8 %a2 to i32
  %eb2 = sext i8 %b2 to i32
  %p2 = mul i32 %ea2, %eb2
  %s2 = add i32 %s1, %p2
  %ea3 = sext i8 %a3 to i32
  %eb3 = sext i8 %b3 to i32
  %p3 = mul i32 %ea3, %eb3
  %s3 = add i32 %s2, %p3
  %out = zext i32 %s3 to i128
  ret i128 %out
}
"""
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "lane_indep_poison_chk", lhs_lane0, rhs_lane0, 32, "checked", True)

    # Selecting lane 1 (which depends on byte 4 = poison) vs clean lane 1 must be NotEqual/UndefinedA.
    lhs_lane1 = lhs_lane0.replace("<i1 true, i1 false, i1 false, i1 false>", "<i1 false, i1 true, i1 false, i1 false>")
    rhs_lane1 = DL + """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i128 @rhs(ptr %p) {
  %a0 = load <16 x i8>, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 16
  %b0 = load <16 x i8>, ptr %pb, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a0, <16 x i8> %b0)
  %kept = select <4 x i1> <i1 false, i1 true, i1 false, i1 false>, <4 x i32> %r, <4 x i32> zeroinitializer
  %out = bitcast <4 x i32> %kept to i128
  ret i128 %out
}
"""
    verify_pair(td, "lane_dep_poison_smt", lhs_lane1, rhs_lane1, 32, "smt", False, smt_expected="UndefinedA")
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "lane_dep_poison_chk", lhs_lane1, rhs_lane1, 32, "checked", False)
    print("  lane-independent poison propagation: OK")


def test_result_noundef(td):
    # Return value is unused, but `call noundef` with poison input triggers immediate UB.
    # Poison byte 3 (j=3, the final accumulation step) so `result_noundef` must be attached
    # to the final add (j == 3), not only earlier partial sums.
    lhs_nd = DL + """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i32 @lhs(ptr %p) {
  %a0 = load <16 x i8>, ptr %p, align 1
  %b0 = load i8, ptr %p, align 1
  %is_p = icmp eq i8 %b0, -1
  %sh = select i1 %is_p, i8 8, i8 0
  %p0 = shl i8 %b0, %sh
  %a = insertelement <16 x i8> %a0, i8 %p0, i32 3
  %_unused = call noundef <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %a0)
  ret i32 0
}
"""
    lhs_plain = lhs_nd.replace("call noundef <4 x i32>", "call <4 x i32>")
    rhs_zero = DL + """
define i32 @rhs(ptr %p) {
  ret i32 0
}
"""
    verify_pair(td, "res_noundef_ub_smt", lhs_nd, rhs_zero, 16, "smt", False, smt_expected="UndefinedA")
    verify_pair(td, "res_plain_ok_smt", lhs_plain, rhs_zero, 16, "smt", True)
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "res_noundef_ub_chk", lhs_nd, rhs_zero, 16, "checked", False)
        verify_pair(td, "res_plain_ok_chk", lhs_plain, rhs_zero, 16, "checked", True)
    print("  result noundef UB contract: OK")


def make_scalar_dot_ir(fn_name, n_elems, is_signed):
    ext = "sext" if is_signed else "zext"
    lines = [f"define i32 @{fn_name}(ptr %p) {{"]
    lane_sums = []
    if n_elems == 32:
        for k in range(4):
            cur = "0"
            for blk, a_base, b_base in [(0, 0, 32), (1, 16, 48)]:
                for j in range(4):
                    idx = 4 * k + j
                    ao, bo = a_base + idx, b_base + idx
                    tag = f"{blk}_{idx}"
                    if ao == 0:
                        lines.append(f"  %a_{tag} = load i8, ptr %p, align 1")
                    else:
                        lines.append(f"  %pa_{tag} = getelementptr inbounds i8, ptr %p, i64 {ao}")
                        lines.append(f"  %a_{tag} = load i8, ptr %pa_{tag}, align 1")
                    lines.append(f"  %pb_{tag} = getelementptr inbounds i8, ptr %p, i64 {bo}")
                    lines.append(f"  %b_{tag} = load i8, ptr %pb_{tag}, align 1")
                    lines.append(f"  %ea_{tag} = {ext} i8 %a_{tag} to i32")
                    lines.append(f"  %eb_{tag} = {ext} i8 %b_{tag} to i32")
                    lines.append(f"  %pr_{tag} = mul i32 %ea_{tag}, %eb_{tag}")
                    lines.append(f"  %s_{k}_{tag} = add i32 {cur}, %pr_{tag}")
                    cur = f"%s_{k}_{tag}"
            lane_sums.append(cur)
    else:
        for k in range(n_elems // 4):
            cur = "0"
            for j in range(4):
                idx = 4 * k + j
                ao, bo = idx, n_elems + idx
                if ao == 0:
                    lines.append(f"  %a_{idx} = load i8, ptr %p, align 1")
                else:
                    lines.append(f"  %pa_{idx} = getelementptr inbounds i8, ptr %p, i64 {ao}")
                    lines.append(f"  %a_{idx} = load i8, ptr %pa_{idx}, align 1")
                lines.append(f"  %pb_{idx} = getelementptr inbounds i8, ptr %p, i64 {bo}")
                lines.append(f"  %b_{idx} = load i8, ptr %pb_{idx}, align 1")
                lines.append(f"  %ea_{idx} = {ext} i8 %a_{idx} to i32")
                lines.append(f"  %eb_{idx} = {ext} i8 %b_{idx} to i32")
                lines.append(f"  %pr_{idx} = mul i32 %ea_{idx}, %eb_{idx}")
                lines.append(f"  %s_{k}_{j} = add i32 {cur}, %pr_{idx}")
                cur = f"%s_{k}_{j}"
            lane_sums.append(cur)
    acc = lane_sums[0]
    for idx, ls in enumerate(lane_sums[1:], 1):
        lines.append(f"  %h_{idx} = add i32 {acc}, {ls}")
        acc = f"%h_{idx}"
    lines.append(f"  ret i32 {acc}")
    lines.append("}")
    return "\n".join(lines) + "\n"


def test_clang_neon_e2e(td):
    if not os.path.isfile(CLANG):
        print("  clang NEON E2E: skipped (no /usr/bin/clang)")
        return
    if platform.system() == "Darwin":
        arm_flags = ["-arch", "arm64", "-march=armv8.2-a+dotprod"]
    elif platform.machine() in ("aarch64", "arm64"):
        arm_flags = ["-march=armv8.2-a+dotprod"]
    else:
        print("  clang NEON E2E: skipped (host cannot emit arm64 NEON headers)")
        return

    neon_c = os.path.join(td, "dot_neon.c")
    with open(neon_c, "w") as f:
        f.write(
            """#include <stdint.h>
#include <arm_neon.h>

int32_t dot_q8_0_16(const uint8_t *p) {
    int8x16_t a = vld1q_s8((const int8_t *)p);
    int8x16_t b = vld1q_s8((const int8_t *)(p + 16));
    int32x4_t acc = vdupq_n_s32(0);
    acc = vdotq_s32(acc, a, b);
    acc = vpaddq_s32(acc, acc);
    acc = vpaddq_s32(acc, acc);
    return vgetq_lane_s32(acc, 0);
}

int32_t dot_q8_0_32(const uint8_t *p) {
    int8x16_t a0 = vld1q_s8((const int8_t *)p);
    int8x16_t a1 = vld1q_s8((const int8_t *)(p + 16));
    int8x16_t b0 = vld1q_s8((const int8_t *)(p + 32));
    int8x16_t b1 = vld1q_s8((const int8_t *)(p + 48));
    int32x4_t acc = vdupq_n_s32(0);
    acc = vdotq_s32(acc, a0, b0);
    acc = vdotq_s32(acc, a1, b1);
    acc = vpaddq_s32(acc, acc);
    acc = vpaddq_s32(acc, acc);
    return vgetq_lane_s32(acc, 0);
}

uint32_t udot_16(const uint8_t *p) {
    uint8x16_t a = vld1q_u8(p);
    uint8x16_t b = vld1q_u8(p + 16);
    uint32x4_t acc = vdupq_n_u32(0);
    acc = vdotq_u32(acc, a, b);
    acc = vpaddq_u32(acc, acc);
    acc = vpaddq_u32(acc, acc);
    return vgetq_lane_u32(acc, 0);
}

int32_t sdot_8(const uint8_t *p) {
    int8x8_t a = vld1_s8((const int8_t *)p);
    int8x8_t b = vld1_s8((const int8_t *)(p + 8));
    int32x2_t acc = vdup_n_s32(0);
    acc = vdot_s32(acc, a, b);
    return vget_lane_s32(vpadd_s32(acc, acc), 0);
}

uint32_t udot_8(const uint8_t *p) {
    uint8x8_t a = vld1_u8(p);
    uint8x8_t b = vld1_u8(p + 8);
    uint32x2_t acc = vdup_n_u32(0);
    acc = vdot_u32(acc, a, b);
    return vget_lane_u32(vpadd_u32(acc, acc), 0);
}
"""
        )

    neon_ll = os.path.join(td, "dot_neon.ll")
    scalar_ll = os.path.join(td, "dot_scalar.ll")
    r1 = run([CLANG] + arm_flags + ["-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", neon_c, "-o", neon_ll])
    assert r1.returncode == 0, f"clang neon failed:\n{r1.stderr}"
    with open(scalar_ll, "w") as f:
        f.write(
            DL
            + make_scalar_dot_ir("dot_q8_0_16", 16, True)
            + make_scalar_dot_ir("dot_q8_0_32", 32, True)
            + make_scalar_dot_ir("udot_16", 16, False)
            + make_scalar_dot_ir("sdot_8", 8, True)
            + make_scalar_dot_ir("udot_8", 8, False)
        )

    with open(neon_ll) as f:
        ir_txt = f.read()
    for intr in (
        "@llvm.aarch64.neon.sdot.v4i32.v16i8",
        "@llvm.aarch64.neon.udot.v4i32.v16i8",
        "@llvm.aarch64.neon.sdot.v2i32.v8i8",
        "@llvm.aarch64.neon.udot.v2i32.v8i8",
    ):
        assert intr in ir_txt, f"expected {intr} in NEON IR"

    cases = [
        ("dot_q8_0_16", 32),
        ("dot_q8_0_32", 64),
        ("udot_16", 32),
        ("sdot_8", 16),
        ("udot_8", 16),
    ]
    for fn_name, nbytes in cases:
        r = run([CHECK_SMT, "--a", neon_ll, fn_name, "--b", scalar_ll, fn_name, "--bytes", str(nbytes)])
        assert r.returncode == 0 and "OracleEqual" in r.stdout, (
            f"clang E2E {fn_name} (smt) failed: rc={r.returncode}\n{r.stdout}\n{r.stderr}"
        )
        if HAS_CHECKER or REQUIRE_CHECKER:
            if not HAS_CHECKER:
                raise AssertionError("pair-checker missing with PEQUIV_REQUIRE_CHECKER=1")
            r = run([CHECK_PAIR, neon_ll, fn_name, scalar_ll, fn_name, str(nbytes), "16"])
            assert "Equal (checked)" in r.stdout, (
                f"clang E2E {fn_name} (checked) failed: rc={r.returncode}\n{r.stdout}\n{r.stderr}"
            )
    print(f"  clang ARM64 NEON E2E ({len(cases)} kernels, SMT + checked): OK")


def test_clang_scalar_vs_neon_repro(td):
    # Regression for 2026-12-17-op-dot-sat-bitblast-timeout.md:
    # Real Clang -O2 scalar C loop (`(int16_t)a[i] * (int16_t)b[i]`, which Clang widens to
    # `mul nsw i32 %b, %a` with reversed operands) vs Clang -O2 NEON `vdot_s32`.
    if not os.path.isfile(CLANG):
        print("  clang scalar-vs-NEON repro: skipped (no /usr/bin/clang)")
        return
    if platform.system() == "Darwin":
        arm_flags = ["-arch", "arm64", "-march=armv8.2-a+dotprod"]
    elif platform.machine() in ("aarch64", "arm64"):
        arm_flags = ["-march=armv8.2-a+dotprod"]
    else:
        print("  clang scalar-vs-NEON repro: skipped (non-arm64 host)")
        return

    scalar_c = os.path.join(td, "repro_scalar.c")
    neon_c = os.path.join(td, "repro_neon.c")
    with open(scalar_c, "w") as f:
        f.write(
            """#include <stdint.h>
int32_t dot4(const uint8_t *p) {
    const int8_t *a = (const int8_t *)p, *b = (const int8_t *)(p + 8);
    int32_t s = 0;
    for (int i = 0; i < 4; i++) s += (int32_t)((int16_t)a[i] * (int16_t)b[i]);
    return s;
}
int32_t dot8(const uint8_t *p) {
    const int8_t *a = (const int8_t *)p, *b = (const int8_t *)(p + 8);
    int32_t s = 0;
    for (int i = 0; i < 8; i++) s += (int32_t)((int16_t)a[i] * (int16_t)b[i]);
    return s;
}
"""
        )
    with open(neon_c, "w") as f:
        f.write(
            """#include <stdint.h>
#include <arm_neon.h>
int32_t dot4(const uint8_t *p) {
    int8x8_t va = vld1_s8((const int8_t *)p);
    int8x8_t vb = vld1_s8((const int8_t *)(p + 8));
    int32x2_t acc = vdot_s32(vdup_n_s32(0), va, vb);
    return vget_lane_s32(acc, 0);
}
int32_t dot8(const uint8_t *p) {
    int8x8_t va = vld1_s8((const int8_t *)p);
    int8x8_t vb = vld1_s8((const int8_t *)(p + 8));
    int32x2_t acc = vdot_s32(vdup_n_s32(0), va, vb);
    return vget_lane_s32(vpadd_s32(acc, acc), 0);
}
"""
        )
    s_ll = os.path.join(td, "repro_scalar.ll")
    n_ll = os.path.join(td, "repro_neon.ll")
    r1 = run([CLANG] + arm_flags + ["-O2", "-fno-strict-aliasing", "-fno-vectorize", "-fno-slp-vectorize", "-S", "-emit-llvm", scalar_c, "-o", s_ll])
    assert r1.returncode == 0, f"clang scalar repro failed:\n{r1.stderr}"
    r2 = run([CLANG] + arm_flags + ["-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", neon_c, "-o", n_ll])
    assert r2.returncode == 0, f"clang neon repro failed:\n{r2.stderr}"
    for fn_name in ("dot4", "dot8"):
        r = run([CHECK_SMT, "--a", s_ll, fn_name, "--b", n_ll, fn_name, "--bytes", "16"])
        assert r.returncode == 0 and "OracleEqual" in r.stdout, (
            f"repro {fn_name} (smt) failed: rc={r.returncode}\n{r.stdout}\n{r.stderr}"
        )
        if HAS_CHECKER or REQUIRE_CHECKER:
            r = run([CHECK_PAIR, s_ll, fn_name, n_ll, fn_name, "16", "16"])
            assert "Equal (checked)" in r.stdout, (
                f"repro {fn_name} (checked) failed: rc={r.returncode}\n{r.stdout}\n{r.stderr}"
            )
    print("  clang scalar-vs-NEON repro (dot4 + dot8, SMT + checked): OK")


def test_narrow_mul_contracts(td):
    # 1. `sext + mul nuw` must NOT be narrowed (negative * positive overflows unsigned -> UB).
    lhs_sext_nuw = DL + """
define i32 @lhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 1
  %b = load i8, ptr %pb, align 1
  %ea = sext i8 %a to i32
  %eb = sext i8 %b to i32
  %r = mul nuw i32 %eb, %ea
  ret i32 %r
}
"""
    rhs_sext_plain = lhs_sext_nuw.replace("mul nuw i32 %eb, %ea", "mul i32 %ea, %eb").replace("@lhs", "@rhs")
    verify_pair(td, "nm_sext_nuw_smt", lhs_sext_nuw, rhs_sext_plain, 2, "smt", False, smt_expected="UndefinedA")
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "nm_sext_nuw_chk", lhs_sext_nuw, rhs_sext_plain, 2, "checked", False)

    # 2. `zext nneg` poison must be preserved through narrowing.
    lhs_zext_nneg = DL + """
define i32 @lhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 1
  %b = load i8, ptr %pb, align 1
  %ea = zext nneg i8 %a to i32
  %eb = zext i8 %b to i32
  %r = mul nuw nsw i32 %eb, %ea
  ret i32 %r
}
"""
    rhs_zext_plain = lhs_zext_nneg.replace("zext nneg i8", "zext i8").replace("mul nuw nsw i32 %eb, %ea", "mul i32 %ea, %eb").replace("@lhs", "@rhs")
    verify_pair(td, "nm_zext_nneg_smt", lhs_zext_nneg, rhs_zext_plain, 2, "smt", False, smt_expected="UndefinedA")
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "nm_zext_nneg_chk", lhs_zext_nneg, rhs_zext_plain, 2, "checked", False)

    # 3. `zext + mul nuw nsw` (no nneg) never overflows i32 -> Equal to explicit i16 multiply (not narrowed).
    lhs_zext_flags = lhs_zext_nneg.replace("zext nneg i8", "zext i8")
    rhs_zext_i16 = DL + """
define i32 @rhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %pb = getelementptr inbounds i8, ptr %p, i64 1
  %b = load i8, ptr %pb, align 1
  %ea = zext i8 %a to i16
  %eb = zext i8 %b to i16
  %p16 = mul i16 %ea, %eb
  %r = zext i16 %p16 to i32
  ret i32 %r
}
"""
    verify_pair(td, "nm_zext_flags_smt", lhs_zext_flags, rhs_zext_i16, 2, "smt", True)
    if HAS_CHECKER or REQUIRE_CHECKER:
        verify_pair(td, "nm_zext_flags_chk", lhs_zext_flags, rhs_zext_i16, 2, "checked", True)

    # 4. Ill-typed IR (`sext i8 to i64` fed into `mul nsw i32`) and use-before-def must be refused,
    #    never silently accepted by narrowing.
    dummy_ll = os.path.join(td, "nm_dummy.ll")
    with open(dummy_ll, "w") as f:
        f.write(DL + "define i32 @rhs(ptr %p) {\n  ret i32 0\n}\n")
    for name, body in [
        ("nm_bad_ty", """
define i32 @lhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %ea = sext i8 %a to i64
  %r = mul nsw i32 %ea, %ea
  ret i32 %r
}
"""),
        ("nm_use_before_def", """
define i32 @lhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %r = mul nsw i32 %ea, %ea
  %ea = sext i8 %a to i32
  ret i32 %r
}
"""),
    ]:
        ll = os.path.join(td, f"{name}.ll")
        with open(ll, "w") as f:
            f.write(DL + body)
        r = run([PEQUIV, "emit", "--a", ll, "lhs", "--b", dummy_ll, "rhs", "--bytes", "2"])
        if r.returncode != 2:
            raise AssertionError(f"{name}: expected refusal rc=2, got rc={r.returncode}\nstderr:\n{r.stderr}")
    print("  narrow_mul UB/flag contracts: OK")


def test_refusals(td):
    refusal_cases = [
        ("bad_ret_ty", "call to '@llvm.aarch64.neon.sdot.v4i32.v16i8' must return <4 x i32>", """
declare <2 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i64 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call <2 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %a)
  %out = bitcast <2 x i32> %r to i64
  ret i64 %out
}
"""),
        ("bad_arg0_ty", "argument 0 of '@llvm.aarch64.neon.sdot.v4i32.v16i8' must have type <4 x i32>", """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<2 x i32>, <16 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<2 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %a)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
        ("bad_arg1_ty", "argument 1 of '@llvm.aarch64.neon.udot.v4i32.v16i8' must have type <16 x i8>", """
declare <4 x i32> @llvm.aarch64.neon.udot.v4i32.v16i8(<4 x i32>, <8 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <8 x i8>, ptr %p, align 1
  %b = load <16 x i8>, ptr %p, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.udot.v4i32.v16i8(<4 x i32> zeroinitializer, <8 x i8> %a, <16 x i8> %b)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
        ("bad_arg2_ty", "argument 2 of '@llvm.aarch64.neon.sdot.v2i32.v8i8' must have type <8 x i8>", """
declare <2 x i32> @llvm.aarch64.neon.sdot.v2i32.v8i8(<2 x i32>, <8 x i8>, <16 x i8>)
define i64 @lhs(ptr %p) {
  %a = load <8 x i8>, ptr %p, align 1
  %b = load <16 x i8>, ptr %p, align 1
  %r = call <2 x i32> @llvm.aarch64.neon.sdot.v2i32.v8i8(<2 x i32> zeroinitializer, <8 x i8> %a, <16 x i8> %b)
  %out = bitcast <2 x i32> %r to i64
  ret i64 %out
}
"""),
        ("unsupported_usdot", "call to '@llvm.aarch64.neon.usdot.v4i32.v16i8' is not supported", """
declare <4 x i32> @llvm.aarch64.neon.usdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.usdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %a)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
        ("unsupported_v4i32_v8i16", "call to '@llvm.aarch64.neon.sdot.v4i32.v8i16' is not supported", """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v8i16(<4 x i32>, <8 x i16>, <8 x i16>)
define i128 @lhs(ptr %p) {
  %a = load <8 x i16>, ptr %p, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v8i16(<4 x i32> zeroinitializer, <8 x i16> %a, <8 x i16> %a)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
        ("unsupported_v8i32_v32i8", "call to '@llvm.aarch64.neon.sdot.v8i32.v32i8' is not supported", """
declare <8 x i32> @llvm.aarch64.neon.sdot.v8i32.v32i8(<8 x i32>, <32 x i8>, <32 x i8>)
define i32 @lhs(ptr %p) {
  %a = load <32 x i8>, ptr %p, align 1
  %r = call <8 x i32> @llvm.aarch64.neon.sdot.v8i32.v32i8(<8 x i32> zeroinitializer, <32 x i8> %a, <32 x i8> %a)
  %l0 = extractelement <8 x i32> %r, i32 0
  ret i32 %l0
}
"""),
        ("too_few_args", "expected ','", """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
        ("too_many_args", "expected ')'", """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %a, <16 x i8> %a)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
        ("range_on_vec_result", "range attribute on '@llvm.aarch64.neon.sdot.v4i32.v16i8' is only supported on a scalar result", """
declare <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)
define i128 @lhs(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call range(i32 0, 10) <4 x i32> @llvm.aarch64.neon.sdot.v4i32.v16i8(<4 x i32> zeroinitializer, <16 x i8> %a, <16 x i8> %a)
  %out = bitcast <4 x i32> %r to i128
  ret i128 %out
}
"""),
    ]
    dummy_ll = os.path.join(td, "dummy.ll")
    with open(dummy_ll, "w") as f:
        f.write(DL + "define i32 @rhs(ptr %p) {\n  ret i32 0\n}\n")
    for name, expected_msg, body in refusal_cases:
        ll = os.path.join(td, f"refuse_{name}.ll")
        with open(ll, "w") as f:
            f.write(DL + body)
        r = run([PEQUIV, "emit", "--a", ll, "lhs", "--b", dummy_ll, "rhs", "--bytes", "16"])
        if r.returncode != 2 or expected_msg not in r.stderr:
            raise AssertionError(
                f"refusal {name}: expected rc=2 and '{expected_msg}' in stderr, got rc={r.returncode}\n"
                f"stderr:\n{r.stderr}"
            )
    print(f"  refusals: {len(refusal_cases)} cases OK")


def main():
    with tempfile.TemporaryDirectory(prefix="pequiv-dot-") as td:
        test_pict_matrix(td)
        test_sdot_vs_udot_not_equal(td)
        test_boundary_overflow_and_wrap(td)
        test_lane_independent_poison(td)
        test_result_noundef(td)
        test_clang_neon_e2e(td)
        test_clang_scalar_vs_neon_repro(td)
        test_narrow_mul_contracts(td)
        test_refusals(td)
    print("test/dot.py: ALL PASS")


if __name__ == "__main__":
    main()
