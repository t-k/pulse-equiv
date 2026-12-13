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


def _extract_width(text: str) -> int:
    m_vec = re.search(r"<(\d+)\s*x\s*i(\d+)>", text)
    if m_vec:
        return int(m_vec.group(1)) * int(m_vec.group(2))
    m_int = re.search(r"\bi(\d+)\b", text)
    if m_int:
        return int(m_int.group(1))
    if "double" in text:
        return 64
    return 32


def estimate_instruction_gates(text: str):
    """Estimate bit-blasted circuit gate cost for one LLVM IR instruction (diagnostic only)."""
    w = _extract_width(text)
    if re.search(r"\b(?:udiv|sdiv|urem|srem)\b", text):
        gates = 5 * w * w
        advice = f"{w}-bit restoring divider (~{gates} gates); try splitting, constant divisor, or narrower slice" if w >= 16 else ""
        return "div/rem", w, gates, advice
    if re.search(r"\bmul\b", text) or re.search(r"@llvm\.[us]mul\.with\.overflow\.", text):
        # Constant-factor multiplication costs roughly popcount(c) * 5 * w; variable*variable is ~3*w^2.
        m_const = re.search(r",\s*(-?\d+)\s*(?:$|[,!])", text)
        if m_const:
            c = abs(int(m_const.group(1)))
            pop = max(1, bin(c).count("1"))
            gates = pop * 5 * w
            advice = f"{w}-bit constant mul (popcount={pop}, ~{gates} gates)" if gates >= 500 else ""
        else:
            gates = 3 * w * w
            advice = f"{w}-bit var*var shift-and-add mul (~{gates} gates); hard for SAT above 8-16 bits" if w >= 16 else ""
        return "mul", w, gates, advice
    if re.search(r"@llvm\.(?:aarch64|x86\.sse42)\.crc32", text):
        gates = 12 * w
        advice = f"CRC32 XOR chain (~{gates} gates); high XOR density can slow CDCL if grouped differently"
        return "crc32", w, gates, advice
    if re.search(r"\bfcmp\b", text):
        return "fcmp", 64, 650, "IEEE 754 f64 key + ordered compare (~650 gates)"
    if re.search(r"\b(?:shl|lshr|ashr)\b", text):
        m_const = re.search(r",\s*\d+\s*(?:$|[,!])", text)
        if m_const:
            return "shift(const)", w, max(1, w // 4), ""
        lg = max(1, w.bit_length())
        gates = 3 * w * lg
        return "shift(var)", w, gates, f"{w}-bit variable barrel shifter (~{gates} gates)" if gates >= 500 else ""
    if re.search(r"\b(?:add|sub|icmp)\b", text) or re.search(r"@llvm\.[us](?:add|sub)\.with\.overflow\.", text):
        return "add/sub/icmp", w, 5 * w, ""
    if re.search(r"\b(?:and|or|xor|select)\b", text):
        return "bitwise/select", w, 2 * w, ""
    if re.search(r"\b(?:load|store)\b", text):
        return "mem", w, max(8, w), ""
    return "other", w, max(1, w // 2), ""


def profile_function(path: str, fn_name: str, side: str):
    items = []
    total = 0
    for lineno, text in extract_function_lines(path, fn_name):
        if text.startswith("define ") or text == "}" or text.endswith(":") or text.startswith("ret ") or text.startswith("br "):
            continue
        op, w, gates, advice = estimate_instruction_gates(text)
        total += gates
        items.append({
            "side": side,
            "line": lineno,
            "op": op,
            "width": w,
            "estimated_gates": gates,
            "instruction": text,
            "advice": advice,
        })
    items.sort(key=lambda x: x["estimated_gates"], reverse=True)
    return total, items


def parse_cnf_stats(output: str):
    m = re.search(r"clauses:\s*(\d+)\s+vars,\s*(\d+)\s+clauses", output)
    if m:
        return {"vars": int(m.group(1)), "clauses": int(m.group(2))}
    return None


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Explain PulseEquiv verdicts, counterexamples, and SAT gate bottlenecks.")
    ap.add_argument("--mode", choices=["smt", "checked"], default="smt")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--bytes", type=int, default=1)
    ap.add_argument("--fuel", type=int, default=64)
    ap.add_argument("--profile", action="store_true", help="Include SAT gate-breakdown profile even on non-Unknown verdicts")
    ap.add_argument("--profile-only", action="store_true", help="Print static SAT gate-breakdown without running the solver")
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    file_a, fn_a = args.a
    file_b, fn_b = args.b

    if args.profile_only:
        tot_a, items_a = profile_function(file_a, fn_a, "A")
        tot_b, items_b = profile_function(file_b, fn_b, "B")
        hotspots = sorted(items_a + items_b, key=lambda x: x["estimated_gates"], reverse=True)[:5]
        prof = {
            "estimated_gates_a": tot_a,
            "estimated_gates_b": tot_b,
            "estimated_total_gates": tot_a + tot_b,
            "top_hotspots": hotspots,
        }
        if args.as_json:
            sys.stdout.write(json.dumps({"gate_profile": prof}, indent=2, sort_keys=True) + "\n")
        else:
            print(f"gate_profile: A~{tot_a} gates, B~{tot_b} gates (total~{tot_a + tot_b})")
            for h in hotspots:
                adv = f"  -- {h['advice']}" if h["advice"] else ""
                print(f"  [{h['side']}] line {h['line']} {h['op']} ({h['width']}b) ~{h['estimated_gates']} gates: {h['instruction']}{adv}")
        return 0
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

    gate_profile = None
    if args.profile or verdict.startswith("Unknown"):
        tot_a, items_a = profile_function(file_a, fn_a, "A")
        tot_b, items_b = profile_function(file_b, fn_b, "B")
        hotspots = sorted(items_a + items_b, key=lambda x: x["estimated_gates"], reverse=True)[:5]
        gate_profile = {
            "estimated_gates_a": tot_a,
            "estimated_gates_b": tot_b,
            "estimated_total_gates": tot_a + tot_b,
            "cnf_stats": parse_cnf_stats(proc.stdout),
            "top_hotspots": hotspots,
        }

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
        **({"gate_profile": gate_profile} if gate_profile is not None else {}),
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
        if gate_profile:
            cnf = gate_profile["cnf_stats"]
            cnf_s = f", cnf={cnf['vars']} vars/{cnf['clauses']} clauses" if cnf else ""
            print(f"gate_profile: A~{gate_profile['estimated_gates_a']}, B~{gate_profile['estimated_gates_b']} gates{cnf_s}")
            for h in gate_profile["top_hotspots"]:
                adv = f"  -- {h['advice']}" if h["advice"] else ""
                print(f"  [{h['side']}] line {h['line']} {h['op']} ({h['width']}b) ~{h['estimated_gates']} gates{adv}")
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
