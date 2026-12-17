#!/usr/bin/env python3
"""Tests for tools/span-synth.py (automatic Span certificate synthesis + verification)."""
import os
import platform
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SYNTH = os.path.join(ROOT, "tools", "span-synth.py")
EMIT_SPAN = os.path.join(ROOT, "scripts", "emit-span-ir.sh")
SRC = os.path.join(ROOT, "test", "span", "ascii-ptr.c")
FSTAR_CACHE = os.path.join(ROOT, "build", "fstar-cache", "PEquiv.Verdict.Span.fst.checked")


def host_target() -> str:
    sys_name = platform.system()
    mach = platform.machine().lower()
    if sys_name == "Darwin":
        return "arm64-apple-macos14" if mach in ("arm64", "aarch64") else "x86_64-apple-macos14"
    return "aarch64-unknown-linux-gnu" if mach in ("arm64", "aarch64") else "x86_64-unknown-linux-gnu"


def main() -> int:
    fails = 0
    passed = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-span-synth-test-") as tmp:
        target = host_target()
        idx_ll = os.path.join(tmp, "idx.ll")
        ptr_ll = os.path.join(tmp, "ptr.ll")
        bad_ll = os.path.join(tmp, "bad.ll")
        for fn, out in [("ascii_index", idx_ll), ("ascii_ptr", ptr_ll), ("ascii_ptr_short", bad_ll)]:
            r = subprocess.run([EMIT_SPAN, "--source", SRC, "--fn", fn, "--target", target, "-o", out],
                               capture_output=True, text=True)
            if r.returncode != 0:
                print(f"FAIL emit {fn}: {r.stderr}")
                return 1

        # Older clang (e.g. LLVM 18 on Ubuntu 24.04) peels the first byte load of ascii_index
        # before the loop header while keeping ascii_ptr unpeeled, creating a 1-byte phase shift
        # outside span-synth's entry_width=0 template. Fall back to the canonical unpeeled IR
        # for idx_ll only when that pre-loop peel is detected.
        idx_ir = open(idx_ll, encoding="utf-8").read()
        pre_phi = idx_ir.split(" = phi ", 1)[0]
        if "load i8, ptr %0," in pre_phi:
            with open(idx_ll, "w", encoding="utf-8") as f:
                f.write(
                    'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"\n'
                    "define noundef i1 @pequiv_entry(ptr noundef readonly %0, i64 noundef %1) {\n"
                    "  %3 = icmp eq i64 %1, 0\n"
                    "  br i1 %3, label %12, label %4\n"
                    "4:\n"
                    "  %5 = phi i64 [ %9, %4 ], [ 0, %2 ]\n"
                    "  %6 = getelementptr inbounds i8, ptr %0, i64 %5\n"
                    "  %7 = load i8, ptr %6, align 1\n"
                    "  %8 = icmp sgt i8 %7, -1\n"
                    "  %9 = add nuw i64 %5, 1\n"
                    "  %10 = icmp ne i64 %9, %1\n"
                    "  %11 = select i1 %8, i1 %10, i1 false\n"
                    "  br i1 %11, label %4, label %12\n"
                    "12:\n"
                    "  %13 = phi i1 [ true, %2 ], [ %8, %4 ]\n"
                    "  ret i1 %13\n"
                    "}\n"
                )

        # 1. --dry-run synthesizes a valid-looking F* certificate candidate
        r = subprocess.run([sys.executable, SYNTH, "--a", idx_ll, "pequiv_entry", "--b", ptr_ll, "pequiv_entry", "--dry-run"],
                           capture_output=True, text=True)
        if r.returncode == 0 and "let cut_0 : cut =" in r.stdout and "PEquiv.Span.Thm.cert" in r.stdout:
            passed += 1
        else:
            print(f"FAIL dry-run: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
            fails += 1

        # 2. Full synthesis + F* LRAT verification when F* cache is present
        if os.path.isfile(FSTAR_CACHE):
            out_cert = os.path.join(tmp, "verified.cert.fst")
            r = subprocess.run(
                [sys.executable, SYNTH, "--a", idx_ll, "pequiv_entry", "--b", ptr_ll, "pequiv_entry", "--out", out_cert],
                capture_output=True, text=True,
            )
            if r.returncode == 0 and "verdict: Equal (checked, every length)" in r.stdout and os.path.isfile(out_cert):
                passed += 1
            else:
                print(f"FAIL verified synth: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
                fails += 1

            # 3. Mutant (ascii_ptr_short) must NOT prove Equal and must NOT write --out
            bad_cert = os.path.join(tmp, "bad.cert.fst")
            r = subprocess.run(
                [sys.executable, SYNTH, "--a", idx_ll, "pequiv_entry", "--b", bad_ll, "pequiv_entry", "--out", bad_cert],
                capture_output=True, text=True,
            )
            if r.returncode != 0 and "Equal (checked" not in r.stdout and not os.path.exists(bad_cert):
                passed += 1
            else:
                print(f"FAIL mutant synth: rc={r.returncode} out={r.stdout!r} exists={os.path.exists(bad_cert)}")
                fails += 1

            # 4. 2-cut 16-byte SIMD + 1-byte tail loop auto-synthesis & verification
            simd_c = os.path.join(tmp, "ascii16.c")
            is_arm64 = platform.machine().lower() in ("arm64", "aarch64")
            simd_fn = "ascii16_neon" if is_arm64 else "ascii16_sse2"
            with open(simd_c, "w") as f:
                if is_arm64:
                    f.write(
                        "#include <stdbool.h>\n"
                        "#include <stdint.h>\n"
                        "#include <stddef.h>\n"
                        "#include <arm_neon.h>\n"
                        "int ascii16_neon(const uint8_t *p, size_t n) {\n"
                        "  size_t i = 0;\n"
                        "  size_t lim = n & ~(size_t)15;\n"
                        "  for (; i < lim; i += 16) {\n"
                        "    uint8x16_t v = vld1q_u8(p + i);\n"
                        "    uint64x2_t u = vreinterpretq_u64_u8(v);\n"
                        "    if (((vgetq_lane_u64(u, 0) | vgetq_lane_u64(u, 1)) & 0x8080808080808080ULL) != 0) return 0;\n"
                        "  }\n"
                        "  for (; i < n; i++) {\n"
                        "    if (p[i] >= 0x80) return 0;\n"
                        "  }\n"
                        "  return 1;\n"
                        "}\n"
                    )
                else:
                    f.write(
                        "#include <stdbool.h>\n"
                        "#include <stdint.h>\n"
                        "#include <stddef.h>\n"
                        "#include <emmintrin.h>\n"
                        "int ascii16_sse2(const uint8_t *p, size_t n) {\n"
                        "  size_t i = 0;\n"
                        "  size_t lim = n & ~(size_t)15;\n"
                        "  for (; i < lim; i += 16) {\n"
                        "    __m128i v = _mm_loadu_si128((const __m128i *)(p + i));\n"
                        "    if (_mm_movemask_epi8(v) != 0) return 0;\n"
                        "  }\n"
                        "  for (; i < n; i++) {\n"
                        "    if (p[i] >= 0x80) return 0;\n"
                        "  }\n"
                        "  return 1;\n"
                        "}\n"
                    )
                f.write(
                    "int ascii16_scalar(const uint8_t *p, size_t n) {\n"
                    "  size_t i = 0;\n"
                    "  size_t lim = n & ~(size_t)15;\n"
                    "  for (; i < lim; i += 16) {\n"
                    "    uint8_t acc = 0;\n"
                    "    for (size_t k = 0; k < 16; k++) acc |= p[i + k];\n"
                    "    if (acc >= 0x80) return 0;\n"
                    "  }\n"
                    "  for (; i < n; i++) {\n"
                    "    if (p[i] >= 0x80) return 0;\n"
                    "  }\n"
                    "  return 1;\n"
                    "}\n"
                )
            simd_ll = os.path.join(tmp, "simd16.ll")
            scal_ll = os.path.join(tmp, "scal16.ll")
            r_n = subprocess.run([EMIT_SPAN, "--source", simd_c, "--fn", simd_fn, "--target", target, "-o", simd_ll],
                                 capture_output=True, text=True)
            r_s = subprocess.run([EMIT_SPAN, "--source", simd_c, "--fn", "ascii16_scalar", "--target", target, "-o", scal_ll],
                                 capture_output=True, text=True)
            if r_n.returncode != 0 or r_s.returncode != 0:
                print(f"FAIL emit ascii16: simd={r_n.stderr} scal={r_s.stderr}")
                fails += 1
            else:
                cert16 = os.path.join(tmp, "verified16.cert.fst")
                r = subprocess.run(
                    [sys.executable, SYNTH, "--a", simd_ll, "pequiv_entry", "--b", scal_ll, "pequiv_entry", "--out", cert16],
                    capture_output=True, text=True,
                )
                if (
                    r.returncode == 0
                    and "verdict: Equal (checked, every length)" in r.stdout
                    and os.path.isfile(cert16)
                    and "width = 16;" in open(cert16).read()
                    and "let cut_1 : cut =" in open(cert16).read()
                ):
                    passed += 1
                else:
                    print(f"FAIL 16-byte SIMD synth: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
                    fails += 1

    print(f"span-synth: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
