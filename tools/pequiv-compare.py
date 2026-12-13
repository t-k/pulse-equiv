#!/usr/bin/env python3
"""One-command equivalence comparison CLI for PulseEquiv.

Accepts C headers (`--header FILE --fn FN`), C sources (`.c`), or LLVM IR (`.ll`),
emits fresh IR into an isolated scratch directory when needed, runs `scripts/pequiv-check`
(`smt`) or `tools/check-pair.sh` (`checked`), formats any counterexample, optionally
cross-checks with `tools/pequiv-oracle.py` (`--oracle`), and atomically writes a JSON
record when `--report` is given.

Verdicts always come from the existing PulseEquiv CLIs; this wrapper does not widen
any soundness guarantee.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone

PEQUIV_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sha256_file(path: str):
    if not path or not os.path.isfile(path):
        return None
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_exe(cmd: str):
    if os.path.isfile(cmd):
        return os.path.abspath(cmd)
    return shutil.which(cmd)


def git_info(repo: str):
    rev = "unknown"
    dirty = None
    try:
        r = subprocess.run(["git", "-C", repo, "rev-parse", "HEAD"], capture_output=True, text=True, check=False)
        if r.returncode == 0:
            rev = r.stdout.strip()
        s = subprocess.run(["git", "-C", repo, "status", "--porcelain"], capture_output=True, text=True, check=False)
        if s.returncode == 0:
            dirty = bool(s.stdout.strip())
    except OSError:
        pass
    return rev, dirty


def write_json_atomic(path: str, data: dict) -> None:
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".pequiv-compare.", dir=parent)
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, indent=2, sort_keys=True)
            f.write("\n")
        os.replace(tmp_path, abs_path)
    except Exception:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
        raise


def emit_header(header: str, fn: str, target: str, defines: list[str], includes: list[str], out_ll: str) -> None:
    cmd = [
        os.path.join(PEQUIV_ROOT, "scripts", "emit-ir.sh"),
        "--header", header,
        "--fn", fn,
        "--target", target,
        "-o", out_ll,
    ]
    for d in defines:
        cmd += ["--define", d]
    for inc in includes:
        cmd += ["--include-dir", inc]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"emit-ir.sh failed for {header} ({fn}):\n{r.stderr.strip() or r.stdout.strip()}")


def emit_source(src: str, target: str, defines: list[str], includes: list[str], out_ll: str) -> None:
    cmd = [
        os.path.join(PEQUIV_ROOT, "scripts", "emit-fn-ir.sh"),
        "--source", src,
        "--target", target,
        "-o", out_ll,
    ]
    for d in defines:
        cmd += ["--define", d]
    for inc in includes:
        cmd += ["--include-dir", inc]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"emit-fn-ir.sh failed for {src}:\n{r.stderr.strip() or r.stdout.strip()}")


def parse_verdict_and_witness(stdout: str):
    verdicts = []
    bytes_hex = []
    bindings = {}
    for line in stdout.splitlines():
        m = re.match(r"^verdict:\s*(.+?)\s*$", line)
        if m:
            verdicts.append(m.group(1))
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
            bindings[m.group(1)] = m.group(2)
    verdict = verdicts[0] if len(verdicts) == 1 else None
    return verdict, len(verdicts), bytes_hex, bindings


def ascii_preview(bytes_hex: list[str]) -> str:
    chars = []
    for b in bytes_hex:
        try:
            v = int(b, 16)
            chars.append(chr(v) if 0x20 <= v <= 0x7E else ".")
        except ValueError:
            chars.append("?")
    return "".join(chars)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Compile (if C) and compare two functions with PulseEquiv.")
    ap.add_argument("--mode", choices=["smt", "checked"], default="checked")
    ap.add_argument("--header", help="C header for single-header two-variant comparison (via emit-ir.sh)")
    ap.add_argument("--fn", help="Function name in --header")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), help="Side A (.ll or .c) and function name")
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), help="Side B (.ll or .c) and function name")
    ap.add_argument("--target", default="arm64-apple-macos14", help="Default clang target triple for C inputs")
    ap.add_argument("--target-a", help="Override target triple for side A")
    ap.add_argument("--target-b", help="Override target triple for side B")
    ap.add_argument("--define-a", action="append", default=[], help="Preprocessor -D macro for side A (repeatable)")
    ap.add_argument("--define-b", action="append", default=[], help="Preprocessor -D macro for side B (repeatable)")
    ap.add_argument("-I", "--include-dir", action="append", default=[], help="Include directory for C inputs (repeatable)")
    ap.add_argument("--bytes", type=int, required=True, help="Readable byte contract length")
    ap.add_argument("--fuel", type=int, default=64, help="Checked-mode fuel")
    ap.add_argument("--timeout", type=int, help="Timeout in seconds (default: 60 smt, 300 checked)")
    ap.add_argument("--oracle", action="store_true", help="Also cross-check with tools/pequiv-oracle.py")
    ap.add_argument("--report", help="Atomically write JSON verification record to this path")
    ap.add_argument("--json", action="store_true", dest="as_json", help="Print JSON record to stdout")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    timeout = args.timeout if args.timeout is not None else (60 if args.mode == "smt" else 300)
    pequiv_rev, pequiv_dirty = git_info(PEQUIV_ROOT)
    default_pequiv = os.path.join(PEQUIV_ROOT, "build", "pequiv")
    env = dict(os.environ)
    if "PEQUIV" not in env:
        env["PEQUIV"] = default_pequiv
    translator_bin = resolve_exe(default_pequiv if args.mode == "checked" else env["PEQUIV"])
    pair_checker = os.path.join(PEQUIV_ROOT, "build", "pair-checker")

    target_a = args.target_a or args.target
    target_b = args.target_b or args.target

    error_msg = None
    verdict = "Unknown"
    exit_code = 4
    checked_equal = False
    bytes_hex: list[str] = []
    bindings: dict[str, str] = {}
    oracle_data = None
    raw_output = ""
    side_a_meta: dict = {}
    side_b_meta: dict = {}

    try:
        using_header = args.header is not None
        using_ab = args.a is not None or args.b is not None
        if using_header and using_ab:
            raise RuntimeError("specify either --header/--fn or --a/--b, not both")
        if using_header:
            if not args.fn:
                raise RuntimeError("--header requires --fn")
        else:
            if not (args.a and args.b):
                raise RuntimeError("specify both --a FILE FN and --b FILE FN (or --header FILE --fn FN)")

        with tempfile.TemporaryDirectory(prefix="pequiv-compare-") as tmp:
            if using_header:
                ir_a = os.path.join(tmp, "side_a.ll")
                ir_b = os.path.join(tmp, "side_b.ll")
                emit_header(args.header, args.fn, target_a, args.define_a, args.include_dir, ir_a)
                emit_header(args.header, args.fn, target_b, args.define_b, args.include_dir, ir_b)
                fn_a = fn_b = "pequiv_entry"
                src_a = src_b = os.path.abspath(args.header)
            else:
                src_a, fn_a = os.path.abspath(args.a[0]), args.a[1]
                src_b, fn_b = os.path.abspath(args.b[0]), args.b[1]
                if src_a.endswith(".ll"):
                    ir_a = src_a
                else:
                    ir_a = os.path.join(tmp, "side_a.ll")
                    emit_source(src_a, target_a, args.define_a, args.include_dir, ir_a)
                if src_b.endswith(".ll"):
                    ir_b = src_b
                else:
                    ir_b = os.path.join(tmp, "side_b.ll")
                    emit_source(src_b, target_b, args.define_b, args.include_dir, ir_b)

            side_a_meta = {"source": src_a, "function": fn_a, "ir_sha256": sha256_file(ir_a)}
            side_b_meta = {"source": src_b, "function": fn_b, "ir_sha256": sha256_file(ir_b)}

            run_env = dict(env)
            if args.mode == "smt":
                cmd = [
                    os.path.join(PEQUIV_ROOT, "scripts", "pequiv-check"),
                    "--a", ir_a, fn_a,
                    "--b", ir_b, fn_b,
                    "--bytes", str(args.bytes),
                    "--timeout", str(timeout),
                ]
            else:
                run_env["PEQUIV_TIME_LIMIT"] = str(timeout)
                cmd = [
                    os.path.join(PEQUIV_ROOT, "tools", "check-pair.sh"),
                    ir_a, fn_a,
                    ir_b, fn_b,
                    str(args.bytes),
                    str(args.fuel),
                ]

            proc = subprocess.run(cmd, capture_output=True, text=True, env=run_env)
            raw_output = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
            parsed_verdict, vcount, bytes_hex, bindings = parse_verdict_and_witness(proc.stdout)
            if parsed_verdict is None:
                verdict = f"Unknown (expected 1 verdict line, got {vcount})"
                exit_code = 3 if args.mode == "smt" else 2
            else:
                verdict = parsed_verdict
                exit_code = proc.returncode
            checked_equal = args.mode == "checked" and exit_code == 0 and verdict == "Equal (checked)"

            if args.oracle:
                ocmd = [
                    sys.executable,
                    os.path.join(PEQUIV_ROOT, "tools", "pequiv-oracle.py"),
                    "--mode", args.mode,
                    "--a", ir_a, fn_a,
                    "--b", ir_b, fn_b,
                    "--bytes", str(args.bytes),
                    "--fuel", str(args.fuel),
                    "--json",
                ]
                orun = subprocess.run(ocmd, capture_output=True, text=True, env=run_env)
                try:
                    oracle_data = json.loads(orun.stdout)
                except json.JSONDecodeError:
                    oracle_data = {"status": "error", "raw": orun.stdout.strip(), "stderr": orun.stderr.strip()}
                if orun.returncode != 0:
                    error_msg = "independent oracle reported a contradiction or failure"
                    if exit_code == 0:
                        exit_code = 1
    except Exception as exc:
        error_msg = str(exc)
        verdict = "Error"
        exit_code = 4

    elapsed = round(time.monotonic() - t0, 3)
    record = {
        "schema_version": 1,
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "mode": args.mode,
        "verdict": verdict,
        "checked": checked_equal,
        "proof_checked": checked_equal,
        "exit_code": exit_code,
        "elapsed_s": elapsed,
        "error": error_msg,
        "contract": {
            "bytes": args.bytes,
            "alignment": 16,
            "timeout_s": timeout,
            **({"fuel": args.fuel} if args.mode == "checked" else {}),
        },
        "side_a": side_a_meta,
        "side_b": side_b_meta,
        "witness": {
            "bytes_hex": bytes_hex,
            "bytes_ascii": ascii_preview(bytes_hex) if bytes_hex else "",
            "bindings": bindings,
        },
        "oracle": oracle_data,
        "pulse_equiv": {
            "revision": pequiv_rev,
            "dirty": pequiv_dirty,
            "translator_sha256": sha256_file(translator_bin),
            "pair_checker_sha256": sha256_file(pair_checker) if args.mode == "checked" else None,
        },
        "raw_output": raw_output,
    }

    if args.report:
        write_json_atomic(args.report, record)

    if args.as_json:
        sys.stdout.write(json.dumps(record, indent=2, sort_keys=True) + "\n")
    else:
        if error_msg:
            sys.stderr.write(f"pequiv-compare error: {error_msg}\n")
        print(f"verdict: {verdict} ({elapsed:.2f}s)")
        if bytes_hex:
            print(f"witness.bytes ({len(bytes_hex)}): {' '.join(bytes_hex)}  ascii=\"{record['witness']['bytes_ascii']}\"")
        for k, v in sorted(bindings.items()):
            print(f"witness.{k}: {v}")
        if oracle_data is not None:
            print(f"oracle.contradictions: {len(oracle_data.get('contradictions', []))}")

    return exit_code


if __name__ == "__main__":
    sys.exit(main())
