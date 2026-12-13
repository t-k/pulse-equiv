#!/usr/bin/env python3
"""Tests for @llvm.x86.avx.ptestz.256 lowering and pequiv-suite.py ISA flags."""

import json
import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
SUITE = os.path.join(ROOT, "tools", "pequiv-suite.py")
CLANG = os.environ.get("PEQUIV_CC", "/usr/bin/clang")
DL = 'target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def test_ptestz_ir_and_mask(td):
    # Distinct a and b operands: ptestz(a, b) == ((a & b) == 0 ? 1 : 0)
    a_ll = os.path.join(td, "pt_a.ll")
    b_ll = os.path.join(td, "pt_b.ll")
    m_ll = os.path.join(td, "pt_m.ll")
    write_ll(a_ll, """
define i32 @f(ptr %p) {
  %a = load <4 x i64>, ptr %p, align 1
  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 32
  %b = load <4 x i64>, ptr %p2, align 1
  %z = call range(i32 0, 2) i32 @llvm.x86.avx.ptestz.256(<4 x i64> noundef %a, <4 x i64> noundef %b)
  ret i32 %z
}
""")
    write_ll(b_ll, """
define i32 @f(ptr %p) {
  %a0 = load i64, ptr %p, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %p, i64 8
  %a1 = load i64, ptr %p1, align 1
  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 16
  %a2 = load i64, ptr %p2, align 1
  %p3 = getelementptr inbounds nuw i8, ptr %p, i64 24
  %a3 = load i64, ptr %p3, align 1
  %q0 = getelementptr inbounds nuw i8, ptr %p, i64 32
  %b0 = load i64, ptr %q0, align 1
  %q1 = getelementptr inbounds nuw i8, ptr %p, i64 40
  %b1 = load i64, ptr %q1, align 1
  %q2 = getelementptr inbounds nuw i8, ptr %p, i64 48
  %b2 = load i64, ptr %q2, align 1
  %q3 = getelementptr inbounds nuw i8, ptr %p, i64 56
  %b3 = load i64, ptr %q3, align 1
  %m0 = and i64 %a0, %b0
  %m1 = and i64 %a1, %b1
  %m2 = and i64 %a2, %b2
  %m3 = and i64 %a3, %b3
  %o0 = or i64 %m0, %m1
  %o1 = or i64 %m2, %m3
  %o2 = or i64 %o0, %o1
  %eq = icmp eq i64 %o2, 0
  %r = zext i1 %eq to i32
  ret i32 %r
}
""")
    write_ll(m_ll, open(b_ll).read().replace("%o1 = or i64 %m2, %m3", "%o1 = or i64 %m2, 0"))
    r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", "64"])
    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"smt eq fail: {r.stdout} {r.stderr}"
    r_ne = run([CHECK_SMT, "--a", a_ll, "f", "--b", m_ll, "f", "--bytes", "64"])
    assert r_ne.returncode == 1 and "verdict: NotEqual" in r_ne.stdout, f"smt ne fail: {r_ne.stdout} {r_ne.stderr}"
    if HAS_CHECKER:
        rc = run([CHECK_PAIR, a_ll, "f", b_ll, "f", "64", "8"])
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"checked eq fail: {rc.stdout} {rc.stderr}"
        rc_ne = run([CHECK_PAIR, a_ll, "f", m_ll, "f", "64", "8"])
        assert rc_ne.returncode == 1 and "NotEqual (replayed)" in rc_ne.stdout, f"checked ne fail: {rc_ne.stdout} {rc_ne.stderr}"
    print("PASS ptestz_ir_and_mask")


def test_real_avx2_and_suite_isa(td):
    avx2_c = os.path.join(td, "avx2.c")
    scalar_c = os.path.join(td, "scalar.c")
    with open(avx2_c, "w", encoding="utf-8") as f:
        f.write("""
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
static inline __m256i loadu(const uint8_t *p) { __m256i v; memcpy(&v, p, sizeof v); return v; }
uint32_t has_nonzero_64(const uint8_t *c) {
  __m256i acc = _mm256_or_si256(loadu(c), loadu(c + 32u));
  return !_mm256_testz_si256(acc, acc) ? 1u : 0u;
}
""")
    with open(scalar_c, "w", encoding="utf-8") as f:
        f.write("""
#include <stdint.h>
uint32_t has_nonzero_64(const uint8_t *c) {
  uint8_t acc = 0;
  #pragma clang loop unroll(full)
  for (uint32_t i = 0; i < 64u; i++) acc |= c[i];
  return acc != 0 ? 1u : 0u;
}
""")
    # Check x86_64 target availability on this clang.
    probe = run([CLANG, "-target", "x86_64-apple-macos14", "-mavx2", "-O2", "-fno-strict-aliasing",
                 "-S", "-emit-llvm", avx2_c, "-o", os.path.join(td, "probe.ll")])
    if probe.returncode != 0:
        # Try Linux x86_64 triple (e.g., on Ubuntu CI).
        target = "x86_64-unknown-linux-gnu"
        probe = run([CLANG, "-target", target, "-mavx2", "-O2", "-fno-strict-aliasing",
                     "-S", "-emit-llvm", avx2_c, "-o", os.path.join(td, "probe.ll")])
        assert probe.returncode == 0, f"x86_64 clang probe failed: {probe.stderr}"
    else:
        target = "x86_64-apple-macos14"

    assert "@llvm.x86.avx.ptestz.256" in open(os.path.join(td, "probe.ll")).read()

    # Run via pequiv-suite.py with "isa": ["avx2"]
    manifest = {
        "schema_version": 1,
        "builds": {
            "avx2": {"kind": "source", "source": avx2_c, "target": target, "isa": ["avx2"]},
            "scalar": {"kind": "source", "source": scalar_c, "target": target},
        },
        "checks": [
            {
                "name": "avx2_vs_scalar_smt",
                "mode": "smt",
                "a": {"build": "avx2", "fn": "has_nonzero_64"},
                "b": {"build": "scalar", "fn": "has_nonzero_64"},
                "bytes": 64,
                "expect": "OracleEqual",
            },
        ],
    }
    if HAS_CHECKER:
        manifest["checks"].append({
            "name": "avx2_vs_scalar_checked",
            "mode": "checked",
            "a": {"build": "avx2", "fn": "has_nonzero_64"},
            "b": {"build": "scalar", "fn": "has_nonzero_64"},
            "bytes": 64,
            "fuel": 10,
            "expect": "Equal (checked)",
        })
    mpath = os.path.join(td, "suite.json")
    with open(mpath, "w", encoding="utf-8") as f:
        json.dump(manifest, f)
    r = run(["python3", SUITE, mpath])
    assert r.returncode == 0, f"suite avx2 failed: {r.stdout} {r.stderr}"

    # Verify disallowed ISA is rejected by pequiv-suite.py
    bad_manifest = dict(manifest)
    bad_manifest["builds"] = {
        "avx2": {"kind": "source", "source": avx2_c, "target": target, "isa": ["avx2 -o /tmp/bad"]},
        "scalar": {"kind": "source", "source": scalar_c, "target": target},
    }
    bad_path = os.path.join(td, "bad_suite.json")
    with open(bad_path, "w", encoding="utf-8") as f:
        json.dump(bad_manifest, f)
    rb = run(["python3", SUITE, bad_path])
    assert rb.returncode != 0 and "unsupported isa" in (rb.stderr + rb.stdout), f"bad isa not rejected: {rb.stdout} {rb.stderr}"
    print("PASS real_avx2_and_suite_isa")


def test_rejections(td):
    bad_ll = os.path.join(td, "bad_pt.ll")
    write_ll(bad_ll, """
define i64 @f(ptr %p) {
  %a = load <4 x i64>, ptr %p, align 1
  %z = call i64 @llvm.x86.avx.ptestz.256(<4 x i64> %a, <4 x i64> %a)
  ret i64 %z
}
""")
    r = run([PEQUIV, "emit", "--a", bad_ll, "f", "--b", bad_ll, "f", "--bytes", "32"])
    assert r.returncode == 2, f"expected rc=2, got {r.returncode}"
    print("PASS rejections")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_ptestz_ir_and_mask(td)
        test_real_avx2_and_suite_isa(td)
        test_rejections(td)
    print("ALL avx2-ptestz tests passed")


if __name__ == "__main__":
    main()
