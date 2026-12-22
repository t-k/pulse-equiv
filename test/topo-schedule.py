#!/usr/bin/env python3
"""Tests for DAG topological scheduling in PEquiv.Sym.Front.

Covers all rows of verification/pict/topo_schedule.tsv plus extra regression checks
for block-order invariance, slow-path merge CNF bound, and alloca + --out-param.
"""
from __future__ import annotations

import csv
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "topo_schedule.tsv")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")

HEADER = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'


def build_dag_chain(name: str, reverse: bool, edge_feature: str, mutate: bool) -> tuple[str, int]:
    """4-stage diamond chain where each stage picks between two paths, ending in exit.

    With reverse=True, downstream blocks appear BEFORE upstream blocks (lowest block IDs),
    so min_blk without topological rank re-executes downstream blocks exponentially / repeatedly.
    Reachable blocks: entry + 4*(a,b,m) + exit = 14 blocks (or +1 for switch).
    """
    # entry -> s0 -> s1 -> s2 -> s3 -> exit
    # Each stage i has branch_a_i, branch_b_i -> join_i.
    # For dup_switch_target, stage 0 uses a switch with duplicate target labels.
    add_val = 2 if mutate else 1
    blocks = []

    if edge_feature == "dup_switch_target":
        entry = (
            "entry",
            """  %x = load i8, ptr %p, align 1
  switch i8 %x, label %b0 [
    i8 1, label %a0
    i8 2, label %a0
    i8 3, label %b0
  ]
""",
        )
    else:
        entry = (
            "entry",
            """  %x = load i8, ptr %p, align 1
  %c0 = icmp ult i8 %x, 128
  br i1 %c0, label %a0, label %b0
""",
        )

    stages = []
    for i in range(4):
        prev_v = "%x" if i == 0 else f"%j{i - 1}"
        ai = (
            f"a{i}",
            f"a{i}:\n  %av{i} = add i8 {prev_v}, {i + 1}\n  br label %m{i}\n",
        )
        bi = (
            f"b{i}",
            f"b{i}:\n  %bv{i} = xor i8 {prev_v}, {i + 3}\n  br label %m{i}\n",
        )
        if i < 3:
            nxt = f"  %c{i + 1} = icmp ult i8 %j{i}, {64 + i * 16}\n  br i1 %c{i + 1}, label %a{i + 1}, label %b{i + 1}\n"
        else:
            nxt = "  br label %exit\n"
        phi_extra = ""
        if i == 0 and edge_feature == "unreachable_phi_pred":
            phi_extra = ", [ 0, %dead_pred ]"
        mi = (
            f"m{i}",
            f"m{i}:\n  %j{i} = phi i8 [ %av{i}, %a{i} ], [ %bv{i}, %b{i} ]{phi_extra}\n{nxt}",
        )
        stages.append((ai, bi, mi))

    exit_blk = (
        "exit",
        f"exit:\n  %res = add i8 %j3, {add_val}\n  ret i8 %res\n",
    )

    body_blocks = []
    for ai, bi, mi in stages:
        body_blocks.extend([ai, bi, mi])
    body_blocks.append(exit_blk)

    if reverse:
        body_blocks = list(reversed(body_blocks))

    extra_blocks = []
    if edge_feature == "unreachable_cycle":
        extra_blocks.append(("dead_loop", "dead_loop:\n  br label %dead_loop2\n"))
        extra_blocks.append(("dead_loop2", "dead_loop2:\n  br label %dead_loop\n"))
    elif edge_feature == "unreachable_phi_pred":
        extra_blocks.append(("dead_pred", "dead_pred:\n  br label %m0\n"))

    # Place unreachable blocks early when reverse=True to test robustness.
    if reverse:
        all_tail = extra_blocks + body_blocks
    else:
        all_tail = body_blocks + extra_blocks

    ir = f"define i8 @{name}(ptr %p) {{\n" + entry[1]
    for _, text in all_tail:
        ir += text
    ir += "}\n\n"
    reachable = 1 + 4 * 3 + 1  # entry + 4*(a,b,m) + exit = 14
    return ir, reachable


def build_diamond_slow(name: str, edge_feature: str, mutate: bool) -> tuple[str, int]:
    """Mirrors trivia_from16 scalar shape: 8-step fast path (high block IDs) jumping to
    a low-numbered slow-path subgraph (8 blocks).

    Without topological scheduling, slow_entry (blk 1) is executed 8 times instead of once.
    """
    bias = 1 if mutate else 0
    # Layout: entry -> fast0, but slow0..slow3 + exit are placed right after entry (low IDs),
    # while fast0..fast7 are placed at the end (high IDs).
    ir = f"define i8 @{name}(ptr %p) {{\n"
    ir += "  %b0 = load i8, ptr %p, align 1\n"
    ir += "  br label %fast0\n"

    # Low-numbered slow path (4 stages + exit)
    phi_in = ", ".join([f"[ %fv{i}, %fast{i} ]" for i in range(8)])
    if edge_feature == "unreachable_phi_pred":
        phi_in += ", [ 0, %dead_pred ]"
    ir += f"slow0:\n  %s0 = phi i8 {phi_in}\n"
    if edge_feature == "dup_switch_target":
        ir += "  switch i8 %s0, label %slow1b [\n    i8 47, label %slow1a\n    i8 42, label %slow1a\n    i8 0, label %slow1b\n  ]\n"
    else:
        ir += "  %sc = icmp eq i8 %s0, 47\n  br i1 %sc, label %slow1a, label %slow1b\n"
    ir += "slow1a:\n  %sa = add i8 %s0, 5\n  br label %slow2\n"
    ir += "slow1b:\n  %sb = xor i8 %s0, 9\n  br label %slow2\n"
    ir += "slow2:\n  %s2 = phi i8 [ %sa, %slow1a ], [ %sb, %slow1b ]\n"
    ir += f"  %out = add i8 %s2, {bias}\n"
    ir += "  ret i8 %out\n"

    if edge_feature == "unreachable_cycle":
        ir += "dead_loop:\n  br label %dead_loop\n"
    elif edge_feature == "unreachable_phi_pred":
        ir += "dead_pred:\n  br label %slow0\n"

    # High-numbered fast path (8 steps, each optionally jumping to slow0)
    for i in range(8):
        prev = "%b0" if i == 0 else f"%fn{i - 1}"
        ir += f"fast{i}:\n"
        ir += f"  %g{i} = getelementptr inbounds i8, ptr %p, i64 {i}\n"
        ir += f"  %l{i} = load i8, ptr %g{i}, align 1\n"
        ir += f"  %fv{i} = add i8 {prev}, %l{i}\n"
        if i < 7:
            ir += f"  %fc{i} = icmp eq i8 %l{i}, 32\n"
            ir += f"  %fn{i} = add i8 %fv{i}, 1\n"
            ir += f"  br i1 %fc{i}, label %fast{i + 1}, label %slow0\n"
        else:
            ir += "  br label %slow0\n"
    ir += "}\n\n"
    # Reachable: entry + slow0 + slow1a + slow1b + slow2 + fast0..fast7 = 1 + 4 + 8 = 13
    return ir, 13


def build_diamond_slow_ref(name: str, mutate: bool) -> str:
    """Semantically identical to build_diamond_slow, laid out in forward topological order."""
    bias = 1 if mutate else 0
    ir = f"define i8 @{name}(ptr %p) {{\n"
    ir += "  %b0 = load i8, ptr %p, align 1\n"
    ir += "  br label %fast0\n"
    for i in range(8):
        prev = "%b0" if i == 0 else f"%fn{i - 1}"
        ir += f"fast{i}:\n"
        ir += f"  %g{i} = getelementptr inbounds i8, ptr %p, i64 {i}\n"
        ir += f"  %l{i} = load i8, ptr %g{i}, align 1\n"
        ir += f"  %fv{i} = add i8 {prev}, %l{i}\n"
        if i < 7:
            ir += f"  %fc{i} = icmp eq i8 %l{i}, 32\n"
            ir += f"  %fn{i} = add i8 %fv{i}, 1\n"
            ir += f"  br i1 %fc{i}, label %fast{i + 1}, label %slow0\n"
        else:
            ir += "  br label %slow0\n"
    phi_in = ", ".join([f"[ %fv{i}, %fast{i} ]" for i in range(8)])
    ir += f"slow0:\n  %s0 = phi i8 {phi_in}\n"
    ir += "  %sc = icmp eq i8 %s0, 47\n  br i1 %sc, label %slow1a, label %slow1b\n"
    ir += "slow1a:\n  %sa = add i8 %s0, 5\n  br label %slow2\n"
    ir += "slow1b:\n  %sb = xor i8 %s0, 9\n  br label %slow2\n"
    ir += "slow2:\n  %s2 = phi i8 [ %sa, %slow1a ], [ %sb, %slow1b ]\n"
    ir += f"  %out = add i8 %s2, {bias}\n"
    ir += "  ret i8 %out\n"
    ir += "}\n\n"
    return ir


def build_loop(name: str, exit_first: bool, edge_feature: str, mutate: bool) -> tuple[str, int]:
    """Bounded 4-iteration loop summing bytes[0..3]."""
    bias = 1 if mutate else 0
    phi_extra = ", [ 0, %dead_pred ]" if edge_feature == "unreachable_phi_pred" else ""
    ir = f"define i8 @{name}(ptr %p) {{\n"
    ir += "  br label %hdr\n"
    if edge_feature == "dup_switch_target":
        hdr = (
            "hdr:\n"
            f"  %i = phi i64 [ 0, %0 ], [ %ni, %body ], [ %ni, %body ], [ %ni, %body ]{phi_extra}\n"
            f"  %acc = phi i8 [ 0, %0 ], [ %nacc, %body ], [ %nacc, %body ], [ %nacc, %body ]{phi_extra}\n"
            "  %done = icmp eq i64 %i, 4\n"
            "  br i1 %done, label %exit, label %body\n"
        )
        body = (
            "body:\n"
            "  %g = getelementptr inbounds i8, ptr %p, i64 %i\n"
            "  %v = load i8, ptr %g, align 1\n"
            "  %nacc = add i8 %acc, %v\n"
            "  %ni = add i64 %i, 1\n"
            "  switch i8 %v, label %hdr [\n    i8 0, label %hdr\n    i8 1, label %hdr\n  ]\n"
        )
    else:
        hdr = (
            "hdr:\n"
            f"  %i = phi i64 [ 0, %0 ], [ %ni, %body ]{phi_extra}\n"
            f"  %acc = phi i8 [ 0, %0 ], [ %nacc, %body ]{phi_extra}\n"
            "  %done = icmp eq i64 %i, 4\n"
            "  br i1 %done, label %exit, label %body\n"
        )
        body = (
            "body:\n"
            "  %g = getelementptr inbounds i8, ptr %p, i64 %i\n"
            "  %v = load i8, ptr %g, align 1\n"
            "  %nacc = add i8 %acc, %v\n"
            "  %ni = add i64 %i, 1\n"
            "  br label %hdr\n"
        )
    exit_b = f"exit:\n  %res = add i8 %acc, {bias}\n  ret i8 %res\n"
    if exit_first:
        ir += hdr + exit_b + body
    else:
        ir += hdr + body + exit_b
    if edge_feature == "unreachable_cycle":
        ir += "dead_loop:\n  br label %dead_loop\n"
    elif edge_feature == "unreachable_phi_pred":
        ir += "dead_pred:\n  br label %hdr\n"
    ir += "}\n\n"
    return ir, 32


def build_self_loop(name: str, mutate: bool) -> tuple[str, int]:
    """Bounded self-loop (single-block cycle): 4 iterations then exit."""
    bias = 1 if mutate else 0
    ir = f"define i8 @{name}(ptr %p) {{\n"
    ir += "  %x = load i8, ptr %p, align 1\n"
    ir += "  br label %loop\n"
    ir += "loop:\n"
    ir += "  %i = phi i8 [ 0, %0 ], [ %ni, %loop ]\n"
    ir += "  %acc = phi i8 [ %x, %0 ], [ %nacc, %loop ]\n"
    ir += "  %nacc = add i8 %acc, 1\n"
    ir += "  %ni = add i8 %i, 1\n"
    ir += "  %cont = icmp ult i8 %ni, 4\n"
    ir += "  br i1 %cont, label %loop, label %exit\n"
    ir += f"exit:\n  %res = add i8 %nacc, {bias}\n  ret i8 %res\n"
    ir += "}\n\n"
    return ir, 16


def build_single_block(name: str, mutate: bool) -> tuple[str, int]:
    bias = 1 if mutate else 0
    ir = f"define i8 @{name}(ptr %p) {{\n"
    ir += "  %x = load i8, ptr %p, align 1\n"
    ir += f"  %y = add i8 %x, {bias}\n"
    ir += "  ret i8 %y\n"
    ir += "}\n\n"
    return ir, 1


def parse_vars(stdout: str) -> int | None:
    m = re.search(r"clauses:\s+(\d+)\s+vars,", stdout)
    return int(m.group(1)) if m else None


def run_pair(ll_a: str, fn_a: str, ll_b: str, fn_b: str, nbytes: int, fuel: int, extra: list[str] | None = None):
    cmd = [CHECK_PAIR, ll_a, fn_a, ll_b, fn_b, str(nbytes), str(fuel)]
    if extra:
        cmd.extend(extra)
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def main() -> int:
    require_checker = os.environ.get("PEQUIV_REQUIRE_CHECKER", "0") == "1"
    if not os.path.isfile(PAIR_CHECKER):
        if require_checker:
            print("FAIL: build/pair-checker is missing (PEQUIV_REQUIRE_CHECKER=1)")
            return 1
        print("topo-schedule: skipped (build/pair-checker not built)")
        return 0

    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if not rows:
        print(f"FAIL: empty PICT table {PICT_TSV}")
        return 1

    passed = 0
    fails = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-topo-") as tmp:
        # 1) All PICT rows
        for idx, row in enumerate(rows, 1):
            shape = row["CFG_SHAPE"]
            edge = row["EDGE_FEATURE"]
            pair_kind = row["PAIR_KIND"]
            fuel_mode = row["FUEL_MODE"]
            mutate = pair_kind == "not_equal"

            if shape == "dag_reverse":
                ir_a, tight_fuel = build_dag_chain("fn_a", True, edge, False)
                ir_b, _ = build_dag_chain("fn_b", False, edge, mutate)
                nbytes = 1
            elif shape == "dag_forward":
                ir_a, tight_fuel = build_dag_chain("fn_a", False, edge, False)
                ir_b, _ = build_dag_chain("fn_b", True, edge, mutate)
                nbytes = 1
            elif shape == "dag_diamond_slow":
                ir_a, tight_fuel = build_diamond_slow("fn_a", edge, False)
                ir_b = build_diamond_slow_ref("fn_b", mutate)
                # Note: dup_switch_target matches 47 or 42 -> slow1a, whereas ref only matches 47.
                # For equal + dup_switch_target, compare against the same semantics in forward order.
                if edge == "dup_switch_target":
                    ir_b = ir_b.replace(
                        "  %sc = icmp eq i8 %s0, 47\n  br i1 %sc, label %slow1a, label %slow1b\n",
                        "  switch i8 %s0, label %slow1b [\n    i8 47, label %slow1a\n    i8 42, label %slow1a\n  ]\n",
                    )
                nbytes = 8
            elif shape == "loop_body_first":
                ir_a, tight_fuel = build_loop("fn_a", False, edge, False)
                ir_b, _ = build_loop("fn_b", False, "normal", mutate)
                nbytes = 4
            elif shape == "loop_exit_first":
                ir_a, tight_fuel = build_loop("fn_a", True, edge, False)
                ir_b, _ = build_loop("fn_b", False, "normal", mutate)
                nbytes = 4
            elif shape == "self_loop":
                ir_a, tight_fuel = build_self_loop("fn_a", False)
                ir_b, _ = build_self_loop("fn_b", mutate)
                nbytes = 1
            elif shape == "single_block":
                ir_a, tight_fuel = build_single_block("fn_a", False)
                ir_b, _ = build_single_block("fn_b", mutate)
                nbytes = 1
            else:
                print(f"FAIL: unknown CFG_SHAPE {shape}")
                return 1

            fuel = tight_fuel if fuel_mode == "tight" else max(tight_fuel * 4, 64)
            ll = os.path.join(tmp, f"case_{idx}.ll")
            with open(ll, "w", encoding="utf-8") as f:
                f.write(HEADER + ir_a + ir_b)

            r = run_pair(ll, "fn_a", ll, "fn_b", nbytes, fuel)
            want_rc = 1 if mutate else 0
            want_verdict = "NotEqual (replayed)" if mutate else "Equal (checked)"
            ok = r.returncode == want_rc and f"verdict: {want_verdict}\n" in r.stdout
            if ok:
                passed += 1
            else:
                fails += 1
                print(
                    f"FAIL PICT row {idx} ({shape}, {edge}, {pair_kind}, {fuel_mode}, fuel={fuel}): "
                    f"rc={r.returncode} (want {want_rc})\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
                )

        # 2) Block-order invariance & CNF size bound on diamond_slow
        ir_rev, tight = build_diamond_slow("fn_rev", "normal", False)
        ir_fwd = build_diamond_slow_ref("fn_fwd", False)
        ll_inv = os.path.join(tmp, "invariance.ll")
        with open(ll_inv, "w", encoding="utf-8") as f:
            f.write(HEADER + ir_rev + ir_fwd)
        r_rev = run_pair(ll_inv, "fn_rev", ll_inv, "fn_rev", 8, tight)
        r_fwd = run_pair(ll_inv, "fn_fwd", ll_inv, "fn_fwd", 8, tight)
        v_rev = parse_vars(r_rev.stdout)
        v_fwd = parse_vars(r_fwd.stdout)
        if r_rev.returncode == 0 and r_fwd.returncode == 0 and v_rev is not None and v_fwd is not None and abs(v_rev - v_fwd) <= max(64, v_fwd // 10):
            passed += 1
        else:
            fails += 1
            print(f"FAIL invariance: rev(rc={r_rev.returncode}, vars={v_rev}) vs fwd(rc={r_fwd.returncode}, vars={v_fwd})")

        # 3) Reverse-order DAG with alloca + --out-param
        ll_out = os.path.join(tmp, "outbuf_rev.ll")
        out_ir = HEADER + """\
define void @out_rev(ptr %in, ptr %out) {
  %x = load i8, ptr %in, align 1
  %slot = alloca i8, align 1
  %c = icmp ult i8 %x, 128
  br i1 %c, label %hi, label %lo
done:
  %v = load i8, ptr %slot, align 1
  store i8 %v, ptr %out, align 1
  ret void
hi:
  %a = add i8 %x, 1
  store i8 %a, ptr %slot, align 1
  br label %done
lo:
  %b = add i8 %x, 1
  store i8 %b, ptr %slot, align 1
  br label %done
}

define void @out_fwd(ptr %in, ptr %out) {
  %x = load i8, ptr %in, align 1
  %y = add i8 %x, 1
  store i8 %y, ptr %out, align 1
  ret void
}
"""
        with open(ll_out, "w", encoding="utf-8") as f:
            f.write(out_ir)
        r_out = run_pair(ll_out, "out_rev", ll_out, "out_fwd", 1, 4, ["--out-param", "1", "--out-bytes", "1"])
        if r_out.returncode == 0 and "verdict: Equal (checked)\n" in r_out.stdout:
            passed += 1
        else:
            fails += 1
            print(f"FAIL alloca+out-param: rc={r_out.returncode}\n{r_out.stdout}\n{r_out.stderr}")

        # 4) Fallback when topological merging loses path-local constant folding and hits an unsupported block
        ll_fb = os.path.join(tmp, "fallback_unsupported.ll")
        fb_ir = HEADER + """\
declare i24 @llvm.fshl.i24(i24, i24, i24)

define i8 @fb_rev(ptr %p) {
  %b0 = load i8, ptr %p, align 1
  %p1 = getelementptr inbounds i8, ptr %p, i64 1
  %b1 = load i8, ptr %p1, align 1
  %g = icmp eq i8 %b0, 0
  %h = icmp eq i8 %b1, 0
  br i1 %g, label %a, label %b
join:
  %pv = phi i1 [ true, %a ], [ false, %b ]
  %q = and i1 %pv, %h
  %r = xor i1 %pv, true
  %bad = and i1 %q, %r
  br i1 %bad, label %dead_unsup, label %ok
ok:
  ret i8 %b0
dead_unsup:
  %z = zext i8 %b0 to i24
  %f = call i24 @llvm.fshl.i24(i24 %z, i24 %z, i24 1)
  %t = trunc i24 %f to i8
  ret i8 %t
a:
  br label %join
b:
  br label %join
}

define i8 @fb_ref(ptr %p) {
  %b0 = load i8, ptr %p, align 1
  ret i8 %b0
}
"""
        with open(ll_fb, "w", encoding="utf-8") as f:
            f.write(fb_ir)
        r_fb = run_pair(ll_fb, "fb_rev", ll_fb, "fb_ref", 2, 16)
        if r_fb.returncode == 0 and "verdict: Equal (checked)\n" in r_fb.stdout:
            passed += 1
        else:
            fails += 1
            print(f"FAIL fallback_unsupported: rc={r_fb.returncode}\n{r_fb.stdout}\n{r_fb.stderr}")

        # 5) Data-dependent early-exit bounded loop: verifies cycle fallback preserves block-order fuel
        # Body (blk 2) < exit0 (blk 3) < exit1 (blk 4) < exit2 (blk 5):
        # Under block-order fallback, all 4 iterations finish before exit0..exit2 run once each
        # (13 steps total). We check both tight fuel=13 and generous fuel=64 with a strict CNF
        # variable bound (to catch any regression where cycle fallback fails and exit blocks run
        # repeatedly under generous fuel).
        ll_early = os.path.join(tmp, "early_exit_loop.ll")
        early_ir = HEADER + """\
define i8 @early_loop(ptr %p) {
  br label %hdr
hdr:
  %i = phi i64 [ 0, %0 ], [ %ni, %body ]
  %acc = phi i8 [ 0, %0 ], [ %nacc, %body ]
  %done = icmp eq i64 %i, 4
  br i1 %done, label %exit0, label %body
body:
  %g = getelementptr inbounds i8, ptr %p, i64 %i
  %v = load i8, ptr %g, align 1
  %nacc = add i8 %acc, %v
  %ni = add i64 %i, 1
  %stop = icmp eq i8 %v, 0
  br i1 %stop, label %exit0, label %hdr
exit0:
  %e0 = phi i8 [ %acc, %hdr ], [ %nacc, %body ]
  %e1 = add i8 %e0, 1
  br label %exit1
exit1:
  %e2 = xor i8 %e1, 3
  br label %exit2
exit2:
  ret i8 %e2
}
"""
        with open(ll_early, "w", encoding="utf-8") as f:
            f.write(early_ir)
        r_early = run_pair(ll_early, "early_loop", ll_early, "early_loop", 4, 13)
        r_early_gen = run_pair(ll_early, "early_loop", ll_early, "early_loop", 4, 64)
        v_early_tight = parse_vars(r_early.stdout)
        v_early_gen = parse_vars(r_early_gen.stdout)
        if (
            r_early.returncode == 0
            and "verdict: Equal (checked)\n" in r_early.stdout
            and r_early_gen.returncode == 0
            and "verdict: Equal (checked)\n" in r_early_gen.stdout
            and v_early_tight is not None
            and v_early_gen is not None
            and v_early_gen == v_early_tight
        ):
            passed += 1
        else:
            fails += 1
            print(
                f"FAIL early_exit_loop: tight(rc={r_early.returncode}, vars={v_early_tight}) "
                f"gen(rc={r_early_gen.returncode}, vars={v_early_gen})\n{r_early.stdout}\n{r_early_gen.stdout}"
            )

        # 6) Fallback when topological merging hits SROutOfFuel (path-local constant folding prunes
        # a dead 8-block chain under original block order in 7 steps, whereas topological order
        # explores the chain and exhausts fuel=7 before retrying in original order).
        ll_fb_fuel = os.path.join(tmp, "fallback_out_of_fuel.ll")
        chain_blks = ""
        for ci in range(8):
            prev = "%b0" if ci == 0 else f"%dc{ci - 1}"
            nxt = "br label %ok" if ci == 7 else f"br label %dead{ci + 1}"
            chain_blks += f"dead{ci}:\n  %dc{ci} = add i8 {prev}, 1\n  {nxt}\n"
        fb_fuel_ir = HEADER + f"""\
define i8 @fb_fuel_rev(ptr %p) {{
  %b0 = load i8, ptr %p, align 1
  %p1 = getelementptr inbounds i8, ptr %p, i64 1
  %b1 = load i8, ptr %p1, align 1
  %g = icmp eq i8 %b0, 0
  %h = icmp eq i8 %b1, 0
  br i1 %g, label %a, label %b
join:
  %pv = phi i1 [ true, %a ], [ false, %b ]
  %q = and i1 %pv, %h
  %r = xor i1 %pv, true
  %bad = and i1 %q, %r
  br i1 %bad, label %dead0, label %ok
ok:
  %rv = phi i8 [ %b0, %join ], [ %dc7, %dead7 ]
  ret i8 %rv
{chain_blks}a:
  br label %join
b:
  br label %join
}}

define i8 @fb_fuel_ref(ptr %p) {{
  %b0 = load i8, ptr %p, align 1
  ret i8 %b0
}}
"""
        with open(ll_fb_fuel, "w", encoding="utf-8") as f:
            f.write(fb_fuel_ir)
        r_fb_fuel = run_pair(ll_fb_fuel, "fb_fuel_rev", ll_fb_fuel, "fb_fuel_ref", 2, 7)
        if r_fb_fuel.returncode == 0 and "verdict: Equal (checked)\n" in r_fb_fuel.stdout:
            passed += 1
        else:
            fails += 1
            print(f"FAIL fallback_out_of_fuel: rc={r_fb_fuel.returncode}\n{r_fb_fuel.stdout}\n{r_fb_fuel.stderr}")

        # 7) Reverse-order DAG with asymmetric freeze counts on two paths (different k must not merge):
        # entry(1) + left(1) + right(1) + join(k=1) + join(k=0) = 5 steps; fuel=4 must refuse, fuel=5 must pass.
        ll_frz = os.path.join(tmp, "freeze_dag.ll")
        frz_ir = HEADER + """\
define i8 @frz_rev(ptr %p) {
  %x = load i8, ptr %p, align 1
  %c = icmp ult i8 %x, 128
  br i1 %c, label %left, label %right
join:
  %v = phi i8 [ %lv, %left ], [ %rv, %right ]
  ret i8 %v
left:
  %lf = freeze i8 %x
  %lv = add i8 %lf, 1
  br label %join
right:
  %rv = add i8 %x, 1
  br label %join
}

define i8 @frz_ref(ptr %p) {
  %x = load i8, ptr %p, align 1
  %y = add i8 %x, 1
  ret i8 %y
}
"""
        with open(ll_frz, "w", encoding="utf-8") as f:
            f.write(frz_ir)
        r_frz4 = run_pair(ll_frz, "frz_rev", ll_frz, "frz_ref", 1, 4)
        r_frz5 = run_pair(ll_frz, "frz_rev", ll_frz, "frz_ref", 1, 5)
        if (
            r_frz4.returncode == 3
            and "verdict: Refused (fuel exhausted: 4; try a larger --fuel)\n" in r_frz4.stdout
            and r_frz5.returncode == 0
            and "verdict: Equal (checked)\n" in r_frz5.stdout
        ):
            passed += 1
        else:
            fails += 1
            print(
                f"FAIL freeze_dag (fuel 4/5): f4(rc={r_frz4.returncode}) f5(rc={r_frz5.returncode})\n"
                f"{r_frz4.stdout}\n{r_frz5.stdout}"
            )

    print(f"topo-schedule: {passed} passed, {fails} failed")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
