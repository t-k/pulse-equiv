#!/usr/bin/env python3
"""One-command equivalence comparison CLI for PulseEquiv.

Accepts C headers (`--header FILE --fn FN`, for 32-bit/size_t scan kernels via emit-ir.sh;
use C sources with `--a`/`--b` when full 64-bit return values matter), C sources (`.c`),
or LLVM IR (`.ll`), emits fresh IR into an isolated scratch directory when needed, runs
`scripts/pequiv-check` (`smt`) or `tools/check-pair.sh` (`checked`), formats any
counterexample, optionally cross-checks with `tools/pequiv-oracle.py` (`--oracle`), and
atomically writes a JSON record when `--report` is given.

Verdicts always come from the existing PulseEquiv CLIs; this wrapper does not widen
any soundness guarantee.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone

PEQUIV_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class _NonExitingParser(argparse.ArgumentParser):
    def error(self, message):
        raise ValueError(message)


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


def extract_flag_value(argv: list[str], flag: str):
    for i, tok in enumerate(argv):
        if tok == flag and i + 1 < len(argv):
            return argv[i + 1]
        if tok.startswith(flag + "="):
            return tok[len(flag) + 1 :]
    return None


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


def exit_code_matches_verdict(mode: str, verdict: str, rc: int) -> bool:
    if mode == "smt":
        if verdict == "OracleEqual":
            return rc == 0
        if verdict in ("NotEqual", "UndefinedA", "UndefinedB"):
            return rc == 1
        if verdict == "Unsupported":
            return rc == 2
        if verdict == "Unknown" or verdict.startswith("Unknown ("):
            return rc == 3
        return False
    if verdict == "Equal (checked)":
        return rc == 0
    if verdict == "NotEqual (replayed)":
        return rc == 1
    if verdict == "Unknown" or verdict.startswith("Unknown ("):
        return rc == 2
    if verdict == "Refused" or verdict.startswith("Refused ("):
        return rc == 3
    return False


def ascii_preview(bytes_hex: list[str]) -> str:
    chars = []
    for b in bytes_hex:
        try:
            v = int(b, 16)
            chars.append(chr(v) if 0x20 <= v <= 0x7E else ".")
        except ValueError:
            chars.append("?")
    return "".join(chars)


def default_host_target() -> str:
    sys_name = platform.system()
    mach = platform.machine().lower()
    if sys_name == "Darwin":
        return "arm64-apple-macos14" if mach in ("arm64", "aarch64") else "x86_64-apple-macos14"
    return "aarch64-unknown-linux-gnu" if mach in ("arm64", "aarch64") else "x86_64-unknown-linux-gnu"


def main(argv=None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    t0 = time.monotonic()
    pequiv_rev, pequiv_dirty = git_info(PEQUIV_ROOT)
    def _pick_exe(rel_build, rel_bin):
        p_build = os.path.join(PEQUIV_ROOT, rel_build)
        p_bin = os.path.join(PEQUIV_ROOT, rel_bin)
        if os.path.isfile(p_build) and os.access(p_build, os.X_OK):
            return p_build
        if os.path.isfile(p_bin) and os.access(p_bin, os.X_OK):
            return p_bin
        return p_build

    default_pequiv = _pick_exe(os.path.join("build", "pequiv"), os.path.join("bin", "pequiv"))
    env = dict(os.environ)
    if "PEQUIV" not in env:
        env["PEQUIV"] = default_pequiv
    pair_checker = _pick_exe(os.path.join("build", "pair-checker"), os.path.join("bin", "pair-checker"))

    ap = _NonExitingParser(description="Compile (if C) and compare two functions with PulseEquiv.")
    ap.add_argument("--mode", choices=["smt", "checked"], default="checked")
    ap.add_argument("--header", help="C header for single-header two-variant comparison (32-bit/size_t scan kernels via emit-ir.sh)")
    ap.add_argument("--fn", help="Function name in --header")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), help="Side A (.ll or .c) and function name")
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), help="Side B (.ll or .c) and function name")
    ap.add_argument("--target", default=default_host_target(), help="Default clang target triple for C inputs")
    ap.add_argument("--target-a", help="Override target triple for side A")
    ap.add_argument("--target-b", help="Override target triple for side B")
    ap.add_argument("--define-a", action="append", default=[], help="Preprocessor -D macro for side A (repeatable)")
    ap.add_argument("--define-b", action="append", default=[], help="Preprocessor -D macro for side B (repeatable)")
    ap.add_argument("-I", "--include-dir", action="append", default=[], help="Include directory for C inputs (repeatable)")
    ap.add_argument("--bytes", type=int, required=True, help="Readable byte contract length")
    ap.add_argument("--fuel", type=int, default=64, help="Checked-mode fuel")
    ap.add_argument("--out-param", type=int, help="0-based output buffer pointer parameter index (checked mode)")
    ap.add_argument("--out-bytes", type=int, help="Writable output buffer size in bytes (checked mode)")
    ap.add_argument("--out-init", choices=["poison", "zero", "symbolic"], help="Initial state of output buffer (checked mode)")
    ap.add_argument("--timeout", type=int, help="Timeout in seconds (default: 60 smt, 300 checked)")
    ap.add_argument("--oracle", action="store_true", help="Also cross-check with tools/pequiv-oracle.py")
    ap.add_argument("--report", help="Atomically write JSON verification record to this path")
    ap.add_argument("--json", action="store_true", dest="as_json", help="Print JSON record to stdout")

    report_path = extract_flag_value(raw_argv, "--report")
    as_json = "--json" in raw_argv
    mode = "checked"
    timeout = 300
    nbytes = None
    fuel = 64
    out_param = None
    out_bytes = None
    out_init = None
    out_flags: list[str] = []
    translator_bin = resolve_exe(default_pequiv)
    report_safe_to_write = True

    error_msg = None
    verdict = "Error"
    exit_code = 4
    checked_equal = False
    bytes_hex: list[str] = []
    bindings: dict[str, str] = {}
    oracle_data = None
    raw_output = ""
    side_a_meta: dict = {}
    side_b_meta: dict = {}

    try:
        args = ap.parse_args(raw_argv)
        report_path = args.report
        as_json = args.as_json
        mode = args.mode
        nbytes = args.bytes
        fuel = args.fuel
        timeout = args.timeout if args.timeout is not None else (60 if mode == "smt" else 300)
        translator_bin = resolve_exe(default_pequiv if mode == "checked" else env["PEQUIV"])
        target_a = args.target_a or args.target
        target_b = args.target_b or args.target

        using_header = args.header is not None
        using_ab = args.a is not None or args.b is not None
        if using_header and using_ab:
            raise RuntimeError("specify either --header/--fn or --a/--b, not both")
        if using_header:
            if not args.fn:
                raise RuntimeError("--header requires --fn")
            input_files = [args.header]
        else:
            if not (args.a and args.b):
                raise RuntimeError("specify both --a FILE FN and --b FILE FN (or --header FILE --fn FN)")
            input_files = [args.a[0], args.b[0]]

        if report_path:
            rep_real = os.path.realpath(os.path.abspath(report_path))
            for inp in input_files:
                if os.path.realpath(os.path.abspath(inp)) == rep_real:
                    report_safe_to_write = False
                    raise RuntimeError(f"--report path collides with input file: {inp}")

        if args.out_param is not None or args.out_bytes is not None or args.out_init is not None:
            if mode != "checked":
                raise RuntimeError("--out-param/--out-bytes/--out-init are only supported in 'checked' mode")
            if args.out_param is None or args.out_bytes is None:
                raise RuntimeError("--out-param and --out-bytes must be given together")
            out_param = int(args.out_param)
            out_bytes = int(args.out_bytes)
            out_init = args.out_init
            out_flags = ["--out-param", str(out_param), "--out-bytes", str(out_bytes)]
            if out_init is not None:
                out_flags += ["--out-init", out_init]

        with tempfile.TemporaryDirectory(prefix="pequiv-compare-") as tmp:
            if using_header:
                ir_a = os.path.join(tmp, "side_a.ll")
                ir_b = os.path.join(tmp, "side_b.ll")
                emit_header(args.header, args.fn, target_a, args.define_a, args.include_dir, ir_a)
                emit_header(args.header, args.fn, target_b, args.define_b, args.include_dir, ir_b)
                fn_a = fn_b = "pequiv_entry"
                src_a = src_b = os.path.abspath(args.header)
                side_a_meta = {
                    "source": src_a,
                    "header_function": args.fn,
                    "function": fn_a,
                    "target": target_a,
                    "defines": list(args.define_a),
                    "ir_sha256": sha256_file(ir_a),
                }
                side_b_meta = {
                    "source": src_b,
                    "header_function": args.fn,
                    "function": fn_b,
                    "target": target_b,
                    "defines": list(args.define_b),
                    "ir_sha256": sha256_file(ir_b),
                }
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
            if mode == "smt":
                cmd = [
                    os.path.join(PEQUIV_ROOT, "scripts", "pequiv-check"),
                    "--a", ir_a, fn_a,
                    "--b", ir_b, fn_b,
                    "--bytes", str(nbytes),
                    "--timeout", str(timeout),
                ]
            else:
                run_env["PEQUIV_TIME_LIMIT"] = str(timeout)
                cmd = [
                    os.path.join(PEQUIV_ROOT, "tools", "check-pair.sh"),
                    ir_a, fn_a,
                    ir_b, fn_b,
                    str(nbytes),
                    str(fuel),
                ] + out_flags

            proc = subprocess.run(cmd, capture_output=True, text=True, env=run_env)
            raw_output = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
            parsed_verdict, vcount, bytes_hex, bindings = parse_verdict_and_witness(proc.stdout)
            if parsed_verdict is None:
                error_msg = f"checker emitted {vcount} verdict lines (rc={proc.returncode})"
                verdict = "Error"
                exit_code = 4
            elif not exit_code_matches_verdict(mode, parsed_verdict, proc.returncode):
                error_msg = f"checker verdict {parsed_verdict!r} disagreed with exit code {proc.returncode}"
                verdict = "Error"
                exit_code = 4
            else:
                verdict = parsed_verdict
                exit_code = proc.returncode
            checked_equal = (error_msg is None) and mode == "checked" and exit_code == 0 and verdict == "Equal (checked)"

            if args.oracle and error_msg is None:
                ocmd = [
                    sys.executable,
                    os.path.join(PEQUIV_ROOT, "tools", "pequiv-oracle.py"),
                    "--mode", mode,
                    "--a", ir_a, fn_a,
                    "--b", ir_b, fn_b,
                    "--bytes", str(nbytes),
                    "--fuel", str(fuel),
                    "--timeout", str(timeout),
                    "--json",
                ]
                orun = subprocess.run(ocmd, capture_output=True, text=True, env=run_env)
                oracle_failed = False
                try:
                    oracle_data = json.loads(orun.stdout)
                    if not isinstance(oracle_data, dict) or "verdict" not in oracle_data or "contradictions" not in oracle_data:
                        oracle_failed = True
                        error_msg = "oracle returned JSON missing required fields"
                except json.JSONDecodeError:
                    oracle_data = {"status": "error", "raw": orun.stdout.strip(), "stderr": orun.stderr.strip()}
                    oracle_failed = True
                    error_msg = "oracle returned invalid JSON"

                if not oracle_failed:
                    if oracle_data.get("verdict") != verdict or oracle_data.get("pequiv_exit_code") != exit_code:
                        oracle_failed = True
                        error_msg = (
                            f"oracle re-check disagreed with primary verdict "
                            f"({oracle_data.get('verdict')} rc={oracle_data.get('pequiv_exit_code')} vs {verdict} rc={exit_code})"
                        )
                    elif orun.returncode != 0 or oracle_data.get("contradictions"):
                        oracle_failed = True
                        error_msg = "independent oracle reported a contradiction or failure"

                if oracle_failed:
                    checked_equal = False
                    verdict = "Error"
                    exit_code = 4
    except Exception as exc:
        error_msg = str(exc)
        verdict = "Error"
        exit_code = 4

    elapsed = round(time.monotonic() - t0, 3)
    footprint = env.get("PEQUIV_FOOTPRINT", "") if mode == "checked" else ""
    record = {
        "schema_version": 1,
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "mode": mode,
        "verdict": verdict,
        "checked": checked_equal,
        "proof_checked": checked_equal,
        "exit_code": exit_code,
        "elapsed_s": elapsed,
        "error": error_msg,
        "contract": {
            "bytes": nbytes,
            "alignment": 16,
            "shared_input_buffer": True,
            "timeout_s": timeout,
            **({"fuel": fuel, "footprint": footprint or None} if mode == "checked" else {}),
            **(
                {"out_param": out_param, "out_bytes": out_bytes, "out_init": out_init or "poison"}
                if out_flags
                else {}
            ),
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
            "pair_checker_sha256": sha256_file(pair_checker) if mode == "checked" else None,
        },
        "raw_output": raw_output,
    }

    if report_path and report_safe_to_write:
        write_json_atomic(report_path, record)

    if as_json:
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
            contras = oracle_data.get("contradictions") if isinstance(oracle_data, dict) else None
            print(f"oracle.contradictions: {len(contras) if isinstance(contras, list) else 'error'}")

    return exit_code


if __name__ == "__main__":
    sys.exit(main())
