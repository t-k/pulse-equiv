#!/usr/bin/env python3
"""Proof bundle producer (`prove-pair`) and solver-free replayer (`replay-pair`) for PulseEquiv.

Schema: `pequiv-bundle-v1`
Trust model: `replay-pair` never invokes a SAT solver. It opens the bundle directory with
O_NOFOLLOW, copies regular files via dir_fd, snapshots and verifies the `pequiv` and
`pair-checker` executables before executing the snapshots, re-translates `a.ll`/`b.ll`,
and runs F*-extracted `Kern.check` with a replay stub that verifies CNF digest and feeds
the stored LRAT proof.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

SCHEMA_VERSION = "pequiv-bundle-v1"
ALLOWED_OUT_INITS = {"poison", "zero", "symbolic"}
ALLOWED_FOOTPRINTS = {"none", "lhs-implied", "window"}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_bundle_digest(manifest: dict) -> str:
    payload = {k: v for k, v in manifest.items() if k != "bundle_digest"}
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return sha256_bytes(canonical)


def find_root_and_bins(root_arg: str | None) -> tuple[Path, Path, Path]:
    root = Path(root_arg).resolve() if root_arg else Path(__file__).resolve().parent.parent
    pequiv = root / "build" / "pequiv"
    if not pequiv.is_file():
        pequiv = root / "bin" / "pequiv"
    checker = root / "build" / "pair-checker"
    if not pequiv.is_file() or not os.access(pequiv, os.X_OK):
        raise RuntimeError(f"pequiv binary not found: {pequiv}")
    if not checker.is_file() or not os.access(checker, os.X_OK):
        raise RuntimeError(f"pair-checker binary not found: {checker}")
    return root, pequiv, checker


def snapshot_executable(src: Path, dst: Path) -> str:
    """Copy executable into private workdir, make executable, and hash the snapshot."""
    shutil.copyfile(src, dst)
    dst.chmod(0o700)
    return sha256_file(dst)


def build_out_flags(out_param: object, out_bytes: object, out_init: object) -> list[str]:
    flags: list[str] = []
    if (out_param is None) != (out_bytes is None):
        raise ValueError("--out-param and --out-bytes must be provided together")
    if out_param is not None and out_bytes is not None:
        if (
            not isinstance(out_param, int)
            or isinstance(out_param, bool)
            or not isinstance(out_bytes, int)
            or isinstance(out_bytes, bool)
            or out_param < 0
            or out_bytes <= 0
        ):
            raise ValueError("invalid --out-param / --out-bytes values")
        flags.extend(["--out-param", str(out_param), "--out-bytes", str(out_bytes)])
        if out_init is not None:
            if not isinstance(out_init, str) or out_init not in ALLOWED_OUT_INITS:
                raise ValueError(f"invalid --out-init: {out_init!r}")
            flags.extend(["--out-init", out_init])
    elif out_init is not None:
        raise ValueError("--out-init requires --out-param and --out-bytes")
    return flags


def write_executable(path: Path, content: str) -> None:
    path.write_text(content, encoding="utf-8")
    path.chmod(0o700)


def read_regular_nofollow(dir_fd: int, name: str) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(name, flags, dir_fd=dir_fd)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise OSError(f"{name} is not a regular file")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def entry_exists_nofollow(dir_fd: int, name: str) -> bool:
    try:
        os.lstat(name, dir_fd=dir_fd)
        return True
    except FileNotFoundError:
        return False


def cmd_prove_pair(args: argparse.Namespace) -> int:
    try:
        _, pequiv_src, checker_src = find_root_and_bins(args.root)
        out_flags = build_out_flags(args.out_param, args.out_bytes, args.out_init)
    except (RuntimeError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 4

    if args.bytes < 0 or args.fuel < 1:
        print("error: --bytes must be >= 0 and --fuel must be >= 1", file=sys.stderr)
        return 4

    bundle_path = Path(args.emit_bundle)
    if bundle_path.is_symlink():
        print(f"error: refusing to write to symlink: {bundle_path}", file=sys.stderr)
        return 4
    bundle_dir = bundle_path.parent.resolve() / bundle_path.name
    if bundle_dir.exists() and not args.force:
        print(f"error: bundle path already exists (use --force to replace): {bundle_dir}", file=sys.stderr)
        return 4

    a_src = Path(args.a[0]).resolve()
    fn_a = args.a[1]
    b_src = Path(args.b[0]).resolve()
    fn_b = args.b[1]
    if not a_src.is_file() or not b_src.is_file():
        print("error: input .ll file not found", file=sys.stderr)
        return 4

    with tempfile.TemporaryDirectory(prefix="pequiv-prove-") as tmp_str:
        work = Path(tmp_str)
        # Snapshot binaries and source IR so recorded digests match executed binaries & inputs.
        pequiv = work / "pequiv_bin"
        checker = work / "pair_checker_bin"
        pequiv_sha = snapshot_executable(pequiv_src, pequiv)
        checker_sha = snapshot_executable(checker_src, checker)

        a_bytes = a_src.read_bytes()
        b_bytes = b_src.read_bytes()
        a_snap = work / "a.ll"
        b_snap = work / "b.ll"
        a_snap.write_bytes(a_bytes)
        b_snap.write_bytes(b_bytes)

        a_tok = work / "a.tokens"
        b_tok = work / "b.tokens"
        tok_cmd = [
            str(pequiv),
            "pair-tokens",
            "--a",
            str(a_snap),
            fn_a,
            "--b",
            str(b_snap),
            fn_b,
            "--out-a",
            str(a_tok),
            "--out-b",
            str(b_tok),
            *out_flags,
        ]
        tok_res = subprocess.run(tok_cmd, capture_output=True, text=True, check=False)
        if tok_res.returncode != 0:
            msg = (tok_res.stderr or tok_res.stdout).strip().splitlines()
            first = msg[0] if msg else "pair-tokens failed"
            print(f"verdict: Refused ({first})")
            return 3

        # Lazy cadical lookup inside shim so trivial empty-clause proofs work without a solver.
        meta_path = work / "solver_meta.json"
        shim_path = work / "solver_shim.py"
        shim_code = f"""#!{sys.executable}
import hashlib, json, shutil, subprocess, sys
from pathlib import Path

args = sys.argv[1:]
if len(args) < 4 or args[0] != "-q" or args[1] != "--lrat":
    sys.stderr.write("unexpected solver args: " + repr(args) + "\\n")
    sys.exit(99)
cadical = shutil.which("cadical")
if not cadical:
    sys.stderr.write("cadical not found in PATH\\n")
    sys.exit(97)
cnf_path = Path(args[2])
proof_path = Path(args[3])
h = hashlib.sha256(cnf_path.read_bytes()).hexdigest()
Path({str(meta_path)!r}).write_text(json.dumps({{"cnf_sha256": h}}), encoding="utf-8")
help_res = subprocess.run([cadical, "--help"], capture_output=True, text=True, check=False)
cmd = [cadical, "-q", "--lrat"]
if "--modelalllits" in (help_res.stdout + help_res.stderr):
    cmd.append("--modelalllits=true")
cmd.extend([str(cnf_path), str(proof_path)])
res = subprocess.run(cmd, check=False)
sys.exit(res.returncode)
"""
        write_executable(shim_path, shim_code)

        prove_env = dict(os.environ)
        if args.footprint != "none":
            prove_env["PEQUIV_FOOTPRINT"] = args.footprint
        else:
            prove_env.pop("PEQUIV_FOOTPRINT", None)
        chk_res = subprocess.run(
            [
                str(checker),
                str(work),
                shlex.quote(str(shim_path)),
                str(args.bytes),
                str(args.fuel),
                str(a_tok),
                str(b_tok),
            ],
            capture_output=True,
            text=True,
            env=prove_env,
            check=False,
        )
        combined = (chk_res.stdout + "\n" + chk_res.stderr).strip()
        if chk_res.returncode != 0 or "verdict: Equal (checked)" not in combined:
            if combined:
                print(combined)
            return chk_res.returncode if chk_res.returncode != 0 else 2
        if args.footprint != "none" and f"footprint: {args.footprint} (ok)" not in combined:
            print(f"verdict: Refused (pair-checker did not confirm footprint mode {args.footprint!r})")
            return 3

        trivial_empty = not meta_path.is_file()
        cnf_sha256: str | None = None
        lrat_sha256: str | None = None
        proof_file = work / "proof.lrat"
        if not trivial_empty:
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            cnf_sha256 = meta["cnf_sha256"]
            if not proof_file.is_file():
                print("error: solver ran but proof.lrat was not produced", file=sys.stderr)
                return 2
            lrat_sha256 = sha256_file(proof_file)

        manifest = {
            "schema": SCHEMA_VERSION,
            "fn_a": fn_a,
            "fn_b": fn_b,
            "bytes": args.bytes,
            "fuel": args.fuel,
            "footprint": args.footprint,
            "out_param": args.out_param,
            "out_bytes": args.out_bytes,
            "out_init": args.out_init if args.out_param is not None else None,
            "a_ll_sha256": sha256_bytes(a_bytes),
            "b_ll_sha256": sha256_bytes(b_bytes),
            "a_tokens_sha256": sha256_file(a_tok),
            "b_tokens_sha256": sha256_file(b_tok),
            "trivial_empty_clause": trivial_empty,
            "cnf_sha256": cnf_sha256,
            "lrat_sha256": lrat_sha256,
            "checker_id": {
                "pequiv_sha256": pequiv_sha,
                "pair_checker_sha256": checker_sha,
            },
        }
        manifest["bundle_digest"] = compute_bundle_digest(manifest)

        bundle_dir.parent.mkdir(parents=True, exist_ok=True)
        staging = Path(tempfile.mkdtemp(prefix=".tmp-pequiv-bundle-", dir=str(bundle_dir.parent)))
        try:
            (staging / "a.ll").write_bytes(a_bytes)
            (staging / "b.ll").write_bytes(b_bytes)
            if not trivial_empty:
                shutil.copyfile(proof_file, staging / "proof.lrat")
            (staging / "manifest.json").write_text(
                json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8"
            )
            if not args.force:
                # Non-force publish: POSIX rename fails atomically if bundle_dir is non-empty dir or exists.
                if bundle_dir.exists() or bundle_dir.is_symlink():
                    raise FileExistsError(f"bundle path already exists: {bundle_dir}")
                os.rename(staging, bundle_dir)
            else:
                if bundle_dir.is_symlink():
                    raise RuntimeError(f"refusing to replace symlink: {bundle_dir}")
                if bundle_dir.exists():
                    backup = Path(tempfile.mkdtemp(prefix=".old-pequiv-bundle-", dir=str(bundle_dir.parent)))
                    backup.rmdir()
                    os.rename(bundle_dir, backup)
                    try:
                        os.rename(staging, bundle_dir)
                    except Exception:
                        os.rename(backup, bundle_dir)
                        raise
                    shutil.rmtree(backup, ignore_errors=True)
                else:
                    os.rename(staging, bundle_dir)
        except Exception as exc:
            shutil.rmtree(staging, ignore_errors=True)
            print(f"error: failed to publish bundle: {exc}", file=sys.stderr)
            return 4

    print(f"bundle: {bundle_dir}")
    print("verdict: Equal (checked)")
    return 0


def cmd_replay_pair(args: argparse.Namespace) -> int:
    try:
        _, pequiv_src, checker_src = find_root_and_bins(args.root)
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 4

    bundle_path = Path(args.bundle)
    if bundle_path.is_symlink():
        print("verdict: Rejected (bundle path is a symlink)")
        return 2

    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        dir_fd = os.open(str(bundle_path), dir_flags)
    except OSError:
        print(f"verdict: Rejected (bundle directory not accessible: {bundle_path})")
        return 2

    with tempfile.TemporaryDirectory(prefix="pequiv-replay-") as tmp_str:
        work = Path(tmp_str)
        try:
            manifest_raw = read_regular_nofollow(dir_fd, "manifest.json")
            a_raw = read_regular_nofollow(dir_fd, "a.ll")
            b_raw = read_regular_nofollow(dir_fd, "b.ll")
            has_lrat_entry = entry_exists_nofollow(dir_fd, "proof.lrat")
            lrat_raw = read_regular_nofollow(dir_fd, "proof.lrat") if has_lrat_entry else None
        except OSError as exc:
            print(f"verdict: Rejected (unsafe or missing bundle file: {exc})")
            return 2
        finally:
            os.close(dir_fd)

        try:
            manifest = json.loads(manifest_raw.decode("utf-8"))
        except Exception as exc:
            print(f"verdict: Rejected (invalid manifest JSON: {exc})")
            return 2

        if not isinstance(manifest, dict):
            print("verdict: Rejected (manifest root must be a JSON object)")
            return 2
        if manifest.get("schema") != SCHEMA_VERSION:
            print(f"verdict: Rejected (unsupported schema: {manifest.get('schema')!r})")
            return 2

        required_keys = {
            "fn_a",
            "fn_b",
            "bytes",
            "fuel",
            "a_ll_sha256",
            "b_ll_sha256",
            "a_tokens_sha256",
            "b_tokens_sha256",
            "trivial_empty_clause",
            "checker_id",
            "bundle_digest",
        }
        if not required_keys.issubset(manifest.keys()):
            print("verdict: Rejected (incomplete manifest)")
            return 2

        if not isinstance(manifest["bundle_digest"], str) or manifest["bundle_digest"] != compute_bundle_digest(manifest):
            print("verdict: Rejected (bundle_digest mismatch)")
            return 2

        fn_a = manifest["fn_a"]
        fn_b = manifest["fn_b"]
        bytes_n = manifest["bytes"]
        fuel_n = manifest["fuel"]
        footprint = manifest.get("footprint", "none")
        if (
            not isinstance(fn_a, str)
            or not isinstance(fn_b, str)
            or not isinstance(footprint, str)
            or footprint not in ALLOWED_FOOTPRINTS
            or not isinstance(bytes_n, int)
            or isinstance(bytes_n, bool)
            or bytes_n < 0
            or not isinstance(fuel_n, int)
            or isinstance(fuel_n, bool)
            or fuel_n < 1
        ):
            print("verdict: Rejected (invalid fn/bytes/fuel in manifest)")
            return 2

        try:
            out_flags = build_out_flags(
                manifest.get("out_param"), manifest.get("out_bytes"), manifest.get("out_init")
            )
        except ValueError as exc:
            print(f"verdict: Rejected ({exc})")
            return 2

        # Snapshot checker binaries once, verify digests, then execute those exact snapshots.
        cid = manifest.get("checker_id")
        if not isinstance(cid, dict):
            print("verdict: Rejected (missing checker_id)")
            return 2
        pequiv = work / "pequiv_bin"
        checker = work / "pair_checker_bin"
        cur_pequiv_sha = snapshot_executable(pequiv_src, pequiv)
        cur_checker_sha = snapshot_executable(checker_src, checker)
        if cid.get("pequiv_sha256") != cur_pequiv_sha or cid.get("pair_checker_sha256") != cur_checker_sha:
            print("verdict: Rejected (checker_id mismatch; re-prove with current toolchain)")
            return 2

        a_snap = work / "a.ll"
        b_snap = work / "b.ll"
        a_snap.write_bytes(a_raw)
        b_snap.write_bytes(b_raw)
        if sha256_bytes(a_raw) != manifest["a_ll_sha256"]:
            print("verdict: Rejected (a.ll sha256 mismatch)")
            return 2
        if sha256_bytes(b_raw) != manifest["b_ll_sha256"]:
            print("verdict: Rejected (b.ll sha256 mismatch)")
            return 2

        trivial_empty = manifest["trivial_empty_clause"]
        if not isinstance(trivial_empty, bool):
            print("verdict: Rejected (invalid trivial_empty_clause)")
            return 2

        lrat_snap = work / "stored.lrat"
        if not trivial_empty:
            if lrat_raw is None:
                print("verdict: Rejected (missing proof.lrat)")
                return 2
            lrat_snap.write_bytes(lrat_raw)
            if sha256_bytes(lrat_raw) != manifest.get("lrat_sha256"):
                print("verdict: Rejected (proof.lrat sha256 mismatch)")
                return 2
            if not isinstance(manifest.get("cnf_sha256"), str):
                print("verdict: Rejected (missing cnf_sha256)")
                return 2
        else:
            if has_lrat_entry or manifest.get("cnf_sha256") is not None or manifest.get("lrat_sha256") is not None:
                print("verdict: Rejected (inconsistent trivial_empty_clause bundle)")
                return 2

        a_tok = work / "a.tokens"
        b_tok = work / "b.tokens"
        tok_res = subprocess.run(
            [
                str(pequiv),
                "pair-tokens",
                "--a",
                str(a_snap),
                fn_a,
                "--b",
                str(b_snap),
                fn_b,
                "--out-a",
                str(a_tok),
                "--out-b",
                str(b_tok),
                *out_flags,
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        if tok_res.returncode != 0:
            print("verdict: Rejected (pair-tokens failed during replay)")
            return 2
        if sha256_file(a_tok) != manifest["a_tokens_sha256"] or sha256_file(b_tok) != manifest["b_tokens_sha256"]:
            print("verdict: Rejected (regenerated tokens digest mismatch)")
            return 2

        stub_invoked = work / "stub_invoked"
        stub_path = work / "replay_stub.py"
        if trivial_empty:
            stub_code = f"""#!{sys.executable}
import sys
sys.stderr.write("replay stub called unexpectedly for trivial_empty_clause bundle\\n")
sys.exit(99)
"""
        else:
            expected_cnf = manifest["cnf_sha256"]
            stub_code = f"""#!{sys.executable}
import hashlib, shutil, sys
from pathlib import Path

args = sys.argv[1:]
if len(args) < 4 or args[0] != "-q" or args[1] != "--lrat":
    sys.exit(99)
cnf_path = Path(args[2])
proof_out = Path(args[3])
actual_cnf = hashlib.sha256(cnf_path.read_bytes()).hexdigest()
if actual_cnf != {expected_cnf!r}:
    sys.stderr.write("cnf_sha256 mismatch during replay\\n")
    sys.exit(98)
shutil.copyfile({str(lrat_snap)!r}, proof_out)
Path({str(stub_invoked)!r}).write_text("ok", encoding="utf-8")
sys.exit(20)
"""
        write_executable(stub_path, stub_code)

        replay_env = dict(os.environ)
        replay_env["PATH"] = "/usr/bin:/bin"
        if footprint != "none":
            replay_env["PEQUIV_FOOTPRINT"] = footprint
        else:
            replay_env.pop("PEQUIV_FOOTPRINT", None)
        chk_res = subprocess.run(
            [
                str(checker),
                str(work),
                shlex.quote(str(stub_path)),
                str(bytes_n),
                str(fuel_n),
                str(a_tok),
                str(b_tok),
            ],
            capture_output=True,
            text=True,
            env=replay_env,
            check=False,
        )
        combined = (chk_res.stdout + "\n" + chk_res.stderr).strip()
        if chk_res.returncode != 0 or "verdict: Equal (checked)" not in combined:
            print("verdict: Rejected (pair-checker rejected replayed proof)")
            return 2
        if footprint != "none" and f"footprint: {footprint} (ok)" not in combined:
            print(f"verdict: Rejected (pair-checker did not confirm footprint mode {footprint!r})")
            return 2

        # Enforce that LRAT bundles actually exercised the replay stub & CNF check.
        if not trivial_empty and not stub_invoked.is_file():
            print("verdict: Rejected (non-trivial bundle bypassed replay stub)")
            return 2
        if trivial_empty and stub_invoked.is_file():
            print("verdict: Rejected (trivial bundle unexpectedly invoked replay stub)")
            return 2

        print("verdict: Equal (replayed)")
        return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="PulseEquiv proof bundle producer & solver-free replayer")
    parser.add_argument("--root", default=None, help="PulseEquiv repository root")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_prove = sub.add_parser("prove-pair", help="Prove pair equivalence and emit pequiv-bundle-v1")
    p_prove.add_argument("--a", nargs=2, metavar=("A_LL", "FN_A"), required=True)
    p_prove.add_argument("--b", nargs=2, metavar=("B_LL", "FN_B"), required=True)
    p_prove.add_argument("--bytes", type=int, required=True)
    p_prove.add_argument("--fuel", type=int, required=True)
    p_prove.add_argument("--out-param", type=int, default=None)
    p_prove.add_argument("--out-bytes", type=int, default=None)
    p_prove.add_argument("--out-init", default=None)
    p_prove.add_argument("--footprint", default="none", choices=sorted(ALLOWED_FOOTPRINTS))
    p_prove.add_argument("--emit-bundle", required=True)
    p_prove.add_argument("--force", action="store_true")

    p_replay = sub.add_parser("replay-pair", help="Replay pequiv-bundle-v1 without any SAT solver")
    p_replay.add_argument("--bundle", required=True)

    args = parser.parse_args()
    if args.cmd == "prove-pair":
        return cmd_prove_pair(args)
    return cmd_replay_pair(args)


if __name__ == "__main__":
    raise SystemExit(main())
