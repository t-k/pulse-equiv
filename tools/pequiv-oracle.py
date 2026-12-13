#!/usr/bin/env python3
"""Independent oracle cross-check for PulseEquiv (does not share the C translator).

Checks:
  1. Official LLVM IR parser (`llvm-as`) validity of both input files.
  2. Native execution via `clang` on concrete byte inputs (for `ret (ptr)` functions)
     and cross-check against PulseEquiv's verdict (SMT or checked).
  3. Optional Alive2 (`alive-tv`) check when installed; explicitly reports `skipped`
     when absent so missing tools are never mistaken for passing checks.

Exit codes:
  0: all enabled checks agree with no contradiction
  1: contradiction detected or invalid LLVM IR / execution error
"""
import argparse
import glob
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def find_llvm_as() -> str:
    found = shutil.which("llvm-as")
    if found:
        return found
    for candidate in ["/opt/homebrew/opt/llvm/bin/llvm-as"] + sorted(
        glob.glob("/opt/homebrew/opt/llvm*/bin/llvm-as"), reverse=True
    ):
        if os.path.exists(candidate):
            return candidate
    return ""


def find_clang() -> str:
    if os.path.exists("/usr/bin/clang"):
        return "/usr/bin/clang"
    return shutil.which("clang") or "clang"


def parse_signature(ll_path: str, fn_name: str):
    """Return (ret_bits, c_abi_single_ptr) or (None, False)."""
    target = f"@{fn_name}("
    non_c_abi = re.compile(r"\b(?:fastcc|coldcc|ghccc|cc\s+\d+|swiftcc|preserve_mostcc|preserve_allcc|byval|sret|inreg|swiftself|swifterror)\b")
    with open(ll_path) as f:
        for line in f:
            s = line.strip()
            if re.match(r"^define\s", s) and target in s:
                m_ret = re.search(r"\bi(1|8|16|32|64)\s+@" + re.escape(fn_name) + r"\(", s)
                if not m_ret:
                    return None, False
                ret_bits = int(m_ret.group(1))
                prefix = s[: m_ret.start()]
                if non_c_abi.search(prefix):
                    return ret_bits, False
                # Match balanced parentheses for the full parameter list
                start_paren = m_ret.end() - 1
                depth = 0
                end_paren = -1
                for i in range(start_paren, len(s)):
                    if s[i] == "(":
                        depth += 1
                    elif s[i] == ")":
                        depth -= 1
                        if depth == 0:
                            end_paren = i
                            break
                if end_paren == -1:
                    return ret_bits, False
                params_str = s[start_paren + 1 : end_paren].strip()
                if not params_str or non_c_abi.search(params_str):
                    return ret_bits, False
                parts = []
                depth = 0
                cur = []
                for ch in params_str:
                    if ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                    elif ch == "," and depth == 0:
                        parts.append("".join(cur).strip())
                        cur = []
                        continue
                    cur.append(ch)
                parts.append("".join(cur).strip())
                is_single_ptr = len(parts) == 1 and re.match(r"^ptr\b", parts[0]) is not None
                return ret_bits, is_single_ptr
    return None, False


def parse_verdict_and_bytes(output: str):
    verdict = "Unknown"
    witness_bytes = None
    for line in output.splitlines():
        m = re.match(r"^verdict:\s*(.+?)\s*$", line)
        if m:
            verdict = m.group(1)
        m = re.match(r"^bytes:\s*(.+)$", line)
        if m:
            toks = m.group(1).strip().split()
            try:
                witness_bytes = [int(t, 16) for t in toks]
            except ValueError:
                pass
        m = re.match(r"^witness:\s*bytes\s*\[([^\]]*)\]", line)
        if m:
            toks = m.group(1).strip().split()
            try:
                witness_bytes = [int(t, 10) for t in toks]
            except ValueError:
                pass
    return verdict, witness_bytes


def extract_target_module(src_path: str, orig_fn: str, new_fn: str, dst_path: str) -> str:
    """Extract target/declare/attributes lines plus only the target function definition.

    Tracks brace depth while ignoring LLVM comments (`;...`) and string literals (`"..."`),
    and drops unrelated definitions and globals that could collide or fail codegen.
    Returns the extracted target function text.
    """
    with open(src_path) as f:
        lines = f.readlines()

    def brace_delta(line: str) -> int:
        in_str = False
        delta = 0
        for ch in line:
            if ch == '"':
                in_str = not in_str
            elif not in_str:
                if ch == ";":
                    break
                elif ch == "{":
                    delta += 1
                elif ch == "}":
                    delta -= 1
        return delta

    out_lines = []
    fn_lines = []
    in_fn = False
    keep_fn = False
    depth = 0
    def_re = re.compile(r"^\s*define\b")
    fn_pat = re.compile(r"@" + re.escape(orig_fn) + r"\(")
    top_keep_re = re.compile(r"^\s*(?:target\b|declare\b|attributes\b|!\d+\s*=)")

    for line in lines:
        if in_fn:
            if keep_fn:
                out_lines.append(line)
                fn_lines.append(line)
            depth += brace_delta(line)
            if depth <= 0:
                in_fn = False
                keep_fn = False
                depth = 0
            continue
        if def_re.match(line):
            is_target = fn_pat.search(line) is not None
            d = brace_delta(line)
            if is_target:
                rewritten = re.sub(r"\bdefine\s+(?:internal|private)\b", "define", line)
                rewritten = fn_pat.sub(f"@{new_fn}(", rewritten, count=1)
                out_lines.append(rewritten)
                fn_lines.append(rewritten)
            if d > 0:
                in_fn = True
                keep_fn = is_target
                depth = d
            continue
        if top_keep_re.match(line):
            out_lines.append(line)

    with open(dst_path, "w") as f:
        f.writelines(out_lines)
    return "".join(fn_lines)


def host_supports_intrinsics(fn_text: str) -> bool:
    mach = platform.machine().lower()
    is_arm64 = mach in ("arm64", "aarch64")
    is_x86 = mach in ("x86_64", "amd64")
    if "@llvm.aarch64." in fn_text and not is_arm64:
        return False
    if "@llvm.x86." in fn_text and not is_x86:
        return False
    return True


def run_native_compare(file_a: str, fn_a: str, file_b: str, fn_b: str, nbytes: int, vectors):
    bits_a, single_ptr_a = parse_signature(file_a, fn_a)
    bits_b, single_ptr_b = parse_signature(file_b, fn_b)
    if bits_a is None or bits_b is None or bits_a != bits_b:
        return {"status": "skipped", "reason": "non-scalar or mismatched return width"}
    if not (single_ptr_a and single_ptr_b):
        return {"status": "skipped", "reason": "native oracle only executes single-ptr functions"}

    clang = find_clang()
    ctype = {1: "uint8_t", 8: "uint8_t", 16: "uint16_t", 32: "uint32_t", 64: "uint64_t"}[bits_a]
    mask = (1 << bits_a) - 1

    with tempfile.TemporaryDirectory(prefix="pequiv-oracle-") as tmp:
        la = os.path.join(tmp, "a.ll")
        lb = os.path.join(tmp, "b.ll")
        txt_a = extract_target_module(file_a, fn_a, "oracle_fn_a", la)
        txt_b = extract_target_module(file_b, fn_b, "oracle_fn_b", lb)
        if not host_supports_intrinsics(txt_a) or not host_supports_intrinsics(txt_b):
            return {"status": "skipped", "reason": f"target-specific intrinsic unsupported on host {platform.machine()}"}

        harness_c = os.path.join(tmp, "harness.c")
        rows = []
        for vec in vectors:
            padded = (vec + [0] * nbytes)[:nbytes]
            rows.append("{{" + ", ".join(str(b & 0xFF) for b in padded) + "}}")
        with open(harness_c, "w") as f:
            f.write(
                "#include <stdalign.h>\n"
                "#include <stdint.h>\n"
                "#include <stdio.h>\n"
                f"extern {ctype} oracle_fn_a(const uint8_t *p);\n"
                f"extern {ctype} oracle_fn_b(const uint8_t *p);\n"
                f"typedef struct {{ alignas(16) uint8_t data[{max(1, nbytes)}]; }} aligned_buf_t;\n"
                f"static const aligned_buf_t vecs[{len(rows)}] = {{\n  "
                + ",\n  ".join(rows)
                + "\n};\n"
                "int main(void) {\n"
                f"  for (size_t i = 0; i < {len(rows)}; i++) {{\n"
                f"    uint64_t a = (uint64_t)oracle_fn_a(vecs[i].data) & {mask}ULL;\n"
                f"    uint64_t b = (uint64_t)oracle_fn_b(vecs[i].data) & {mask}ULL;\n"
                '    printf("%zu %llu %llu\\n", i, (unsigned long long)a, (unsigned long long)b);\n'
                "  }\n"
                "  return 0;\n"
                "}\n"
            )

        exe = os.path.join(tmp, "oracle_bin")
        r = subprocess.run([clang, "-O0", "-Wno-override-module", la, lb, harness_c, "-o", exe],
                           capture_output=True, text=True)
        if r.returncode != 0:
            return {"status": "compile_error", "stderr": r.stderr.strip()}

        run = subprocess.run([exe], capture_output=True, text=True)
        if run.returncode != 0:
            return {"status": "runtime_error", "returncode": run.returncode, "stderr": run.stderr.strip()}

        mismatches = []
        for line in run.stdout.splitlines():
            parts = line.split()
            if len(parts) == 3:
                idx, a_val, b_val = int(parts[0]), int(parts[1]), int(parts[2])
                if a_val != b_val:
                    mismatches.append({"vector_index": idx, "a": a_val, "b": b_val})
        return {"status": "ok", "vectors_tested": len(rows), "mismatches": mismatches}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Cross-check PulseEquiv against independent LLVM/native oracles.")
    ap.add_argument("--mode", choices=["smt", "checked"], default="smt")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--bytes", type=int, required=True)
    ap.add_argument("--fuel", type=int, default=64)
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    file_a, fn_a = args.a
    file_b, fn_b = args.b
    llvm_as = find_llvm_as()
    contradictions = []

    # 1. Official LLVM IR parser check
    llvm_as_result = {"tool": llvm_as, "status": "skipped"}
    if os.path.exists(llvm_as):
        with tempfile.TemporaryDirectory(prefix="pequiv-llvmas-") as tmp:
            ra = subprocess.run([llvm_as, file_a, "-o", os.path.join(tmp, "a.bc")], capture_output=True, text=True)
            rb = subprocess.run([llvm_as, file_b, "-o", os.path.join(tmp, "b.bc")], capture_output=True, text=True)
            if ra.returncode != 0 or rb.returncode != 0:
                llvm_as_result = {
                    "tool": llvm_as,
                    "status": "invalid_ir",
                    "stderr_a": ra.stderr.strip(),
                    "stderr_b": rb.stderr.strip(),
                }
                contradictions.append("llvm-as rejected input IR")
            else:
                llvm_as_result = {"tool": llvm_as, "status": "ok"}

    # 2. PulseEquiv CLI check
    if args.mode == "smt":
        cmd = [
            os.path.join(ROOT, "scripts", "pequiv-check"),
            "--a", file_a, fn_a, "--b", file_b, fn_b,
            "--bytes", str(args.bytes), "--timeout", str(args.timeout),
        ]
    else:
        cmd = [
            os.path.join(ROOT, "tools", "check-pair.sh"),
            file_a, fn_a, file_b, fn_b, str(args.bytes), str(args.fuel),
        ]
    peq = subprocess.run(cmd, capture_output=True, text=True)
    verdict, witness_bytes = parse_verdict_and_bytes(peq.stdout)
    if peq.returncode >= 3 or verdict.startswith("Unknown") or verdict.startswith("Error"):
        contradictions.append(f"PulseEquiv did not produce a definitive verdict (rc={peq.returncode}, verdict={verdict})")

    # 3. Native execution oracle on deterministic boundary vectors (+ witness if present)
    vectors = [
        [0x00] * args.bytes,
        [0xFF] * args.bytes,
        [0x7F] * args.bytes,
        [0x80] * args.bytes,
        [(i * 37 + 13) & 0xFF for i in range(args.bytes)],
    ]
    if witness_bytes is not None:
        vectors.append(witness_bytes)

    native_result = {"status": "skipped", "reason": "input IR invalid"}
    if llvm_as_result["status"] != "invalid_ir" and args.bytes >= 1:
        native_result = run_native_compare(file_a, fn_a, file_b, fn_b, args.bytes, vectors)
        if native_result["status"] in ("compile_error", "runtime_error"):
            contradictions.append(f"native oracle failed ({native_result['status']})")
        elif native_result["status"] == "ok":
            is_equal = verdict in ("OracleEqual", "Equal (checked)")
            if is_equal and native_result["mismatches"]:
                contradictions.append(
                    f"PulseEquiv reported {verdict} but native execution found {len(native_result['mismatches'])} mismatch(es)"
                )

    # 4. Alive2 (optional)
    alive_tv = shutil.which("alive-tv")
    if not alive_tv:
        alive2_result = {"status": "skipped", "reason": "alive-tv not installed"}
    elif llvm_as_result["status"] == "invalid_ir":
        alive2_result = {"status": "skipped", "reason": "input IR invalid"}
    elif fn_a != fn_b:
        alive2_result = {"status": "skipped", "reason": "function names differ"}
    else:
        ar = subprocess.run([alive_tv, "--func=" + fn_a, file_a, file_b], capture_output=True, text=True)
        says_not_verify = "Transformation doesn't verify" in ar.stdout
        is_equal = verdict in ("OracleEqual", "Equal (checked)")
        tool_failed = ar.returncode != 0 and not says_not_verify
        contradicts = tool_failed or (says_not_verify and is_equal)
        alive2_result = {
            "status": "failed" if contradicts else ("counterexample" if says_not_verify else "ok"),
            "tool": alive_tv,
            "returncode": ar.returncode,
            "stdout": ar.stdout.strip()[:2000],
            "stderr": ar.stderr.strip()[:2000],
        }
        if contradicts:
            contradictions.append(f"alive-tv disagreed or failed (rc={ar.returncode})")

    report = {
        "mode": args.mode,
        "verdict": verdict,
        "pequiv_exit_code": peq.returncode,
        "llvm_as": llvm_as_result,
        "native_oracle": native_result,
        "alive2": alive2_result,
        "contradictions": contradictions,
    }

    if args.as_json:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    else:
        print(f"verdict: {verdict} (exit {peq.returncode})")
        print(f"llvm-as: {llvm_as_result['status']}")
        print(f"native-oracle: {native_result['status']} (mismatches={len(native_result.get('mismatches', []))})")
        print(f"alive2: {alive2_result['status']}")
        if contradictions:
            for c in contradictions:
                print(f"CONTRADICTION: {c}")

    return 0 if not contradictions else 1


if __name__ == "__main__":
    sys.exit(main())
