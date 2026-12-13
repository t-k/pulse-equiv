#!/usr/bin/env python3
"""Explain a PulseEquiv verdict and counterexample in structured human-readable or JSON form.

The verdict and exit code always come from `scripts/pequiv-check` or `tools/check-pair.sh`.
Instruction hints are diagnostic aids only and never override the checker verdict.
"""
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def parse_smt_int(lit: str):
    lit = lit.strip()
    if lit.startswith("#x"):
        bits = (len(lit) - 2) * 4
        u = int(lit[2:], 16)
    elif lit.startswith("#b"):
        bits = len(lit) - 2
        u = int(lit[2:], 2)
    elif lit.isdigit():
        return {"raw": lit, "unsigned": int(lit)}
    else:
        return {"raw": lit}
    s = u - (1 << bits) if bits > 0 and (u & (1 << (bits - 1))) else u
    return {"raw": lit, "bits": bits, "unsigned": u, "signed": s}


def extract_function_lines(path: str, fn_name: str):
    if not os.path.isfile(path):
        return []
    out = []
    in_fn = False
    target = f"@{fn_name}("
    with open(path) as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not in_fn:
                if s.startswith("define ") and target in s:
                    in_fn = True
                    out.append((lineno, s))
            else:
                out.append((lineno, s))
                if s == "}":
                    break
    return out


def find_ub_hints(path: str, fn_name: str):
    patterns = [
        (r"\bnoundef\b", "noundef contract (poison value causes immediate UB)"),
        (r"\b(?:add|sub|mul|shl|trunc)\b.*\b(?:nsw|nuw)\b", "nsw/nuw overflow produces poison"),
        (r"\b(?:udiv|sdiv|lshr|ashr)\b.*\bexact\b", "exact flag produces poison on remainder/shifted-out bits"),
        (r"\b(?:udiv|sdiv|urem|srem)\b", "division/remainder (zero divisor or INT_MIN / -1 is UB)"),
        (r"@llvm\.cttz\.", "cttz intrinsic (zero input is poison when flag is true)"),
        (r"\bload\b", "memory load (out-of-bounds or misaligned load is UB)"),
        (r"\bstore\b", "memory store (dead slot, out-of-bounds, or misaligned store is UB)"),
        (r"\bbr\s+i1\b", "conditional branch (branching on poison is UB)"),
    ]
    hints = []
    for lineno, text in extract_function_lines(path, fn_name):
        if text.startswith("define ") or text == "}":
            continue
        for pat, reason in patterns:
            if re.search(pat, text):
                hints.append({"line": lineno, "instruction": text, "hint": reason})
                break
    return hints


def parse_output(output: str):
    verdict = "Unknown"
    bytes_hex = []
    bindings = {}
    for line in output.splitlines():
        m = re.match(r"^verdict:\s*(.+?)\s*$", line)
        if m:
            verdict = m.group(1)
            continue
        m = re.match(r"^bytes:\s*(.*)$", line)
        if m:
            bytes_hex = [tok for tok in m.group(1).strip().split() if tok]
            continue
        m = re.match(r"^witness:\s*bytes\s*\[([^\]]*)\]", line)
        if m:
            toks = m.group(1).strip().split()
            try:
                bytes_hex = [f"{int(tok, 10):02x}" for tok in toks]
            except ValueError:
                pass
            continue
        m = re.match(r"^(arg\.\d+|A\.ret|B\.ret)\s*=\s*(.+?)\s*$", line)
        if m:
            bindings[m.group(1)] = parse_smt_int(m.group(2))
    return verdict, bytes_hex, bindings


def ascii_preview(bytes_hex):
    chars = []
    for b in bytes_hex:
        try:
            v = int(b, 16)
            chars.append(chr(v) if 0x20 <= v <= 0x7E else ".")
        except ValueError:
            chars.append("?")
    return "".join(chars)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Explain PulseEquiv verdicts and counterexamples.")
    ap.add_argument("--mode", choices=["smt", "checked"], default="smt")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--bytes", type=int, required=True)
    ap.add_argument("--fuel", type=int, default=64)
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    file_a, fn_a = args.a
    file_b, fn_b = args.b
    if args.mode == "smt":
        cmd = [
            os.path.join(ROOT, "scripts", "pequiv-check"),
            "--a", file_a, fn_a,
            "--b", file_b, fn_b,
            "--bytes", str(args.bytes),
        ]
    else:
        cmd = [
            os.path.join(ROOT, "tools", "check-pair.sh"),
            file_a, fn_a,
            file_b, fn_b,
            str(args.bytes),
            str(args.fuel),
        ]

    proc = subprocess.run(cmd, capture_output=True, text=True)
    verdict, bytes_hex, bindings = parse_output(proc.stdout)

    diff = None
    if "A.ret" in bindings and "B.ret" in bindings:
        a_u = bindings["A.ret"].get("unsigned")
        b_u = bindings["B.ret"].get("unsigned")
        if a_u is not None and b_u is not None:
            diff = {"a": bindings["A.ret"], "b": bindings["B.ret"], "xor_hex": hex(a_u ^ b_u)}

    hints = []
    if verdict.startswith("UndefinedA"):
        hints = find_ub_hints(file_a, fn_a)
    elif verdict.startswith("UndefinedB"):
        hints = find_ub_hints(file_b, fn_b)

    data = {
        "mode": args.mode,
        "verdict": verdict,
        "exit_code": proc.returncode,
        "input": {
            "bytes_hex": bytes_hex,
            "bytes_ascii": ascii_preview(bytes_hex) if bytes_hex else "",
            "scalar_args": {k: v for k, v in sorted(bindings.items()) if k.startswith("arg.")},
        },
        "return_diff": diff,
        "diagnostic_hints": hints,
    }

    if args.as_json:
        sys.stdout.write(json.dumps(data, indent=2, sort_keys=True) + "\n")
    else:
        print(f"verdict: {verdict}")
        if bytes_hex:
            print(f"input.bytes ({len(bytes_hex)}): {' '.join(bytes_hex)}  ascii=\"{data['input']['bytes_ascii']}\"")
        for k, v in data["input"]["scalar_args"].items():
            print(f"input.{k}: {v['raw']} (u={v.get('unsigned')}, s={v.get('signed')})")
        if diff:
            print(f"diff: A.ret={diff['a']['raw']} vs B.ret={diff['b']['raw']} (xor={diff['xor_hex']})")
        if hints:
            print("hints (diagnostic only):")
            for h in hints[:5]:
                print(f"  line {h['line']}: {h['instruction']}  -- {h['hint']}")
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
