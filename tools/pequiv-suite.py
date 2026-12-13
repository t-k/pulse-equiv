#!/usr/bin/env python3
"""Declarative equivalence-check suite runner for PulseEquiv.

Reads a JSON manifest describing C builds (`emit-ir.sh` / `emit-fn-ir.sh`, with
optional source mutations) and equivalence checks (`smt` via `scripts/pequiv-check`
or `checked` via `tools/check-pair.sh`), compiles fresh IR in an isolated scratch
directory, runs checks in parallel, and optionally writes a machine-readable JSON
report.

Verdicts always come from the existing PulseEquiv CLIs; this runner does not widen
any soundness guarantee.
"""
import argparse
import concurrent.futures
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


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def git_info(repo: str) -> tuple[str, bool]:
    rev = "unknown"
    dirty = False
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


def expand_path(raw: str, repo_root: str) -> str:
    s = raw.replace("${REPO_ROOT}", repo_root).replace("${PEQUIV_ROOT}", PEQUIV_ROOT)
    if os.path.isabs(s):
        return os.path.normpath(s)
    return os.path.normpath(os.path.join(repo_root, s))


def apply_mutation(src_path: str, dst_dir: str, mut: dict) -> str:
    with open(src_path, "r") as f:
        orig = f.read()
    find = mut["find"]
    replace = mut["replace"]
    use_regex = bool(mut.get("regex", False))
    count = int(mut.get("count", 1))
    if use_regex:
        mutated, n = re.subn(find, replace, orig, count=count)
    else:
        if count <= 0:
            mutated = orig.replace(find, replace)
            n = orig.count(find)
        else:
            mutated = orig.replace(find, replace, count)
            n = 1 if find in orig else 0
    if n == 0 or mutated == orig:
        raise RuntimeError(f"mutation did not change {src_path} (find={find!r})")
    os.makedirs(dst_dir, exist_ok=True)
    out_path = os.path.join(dst_dir, os.path.basename(src_path))
    with open(out_path, "w") as f:
        f.write(mutated)
    return out_path


def emit_build(name: str, spec: dict, repo_root: str, work_dir: str) -> str:
    kind = spec.get("kind")
    if kind not in ("header", "source"):
        raise RuntimeError(f"build '{name}': unsupported kind {kind!r} (expected 'header' or 'source')")
    target = spec["target"]
    defines = list(spec.get("defines", []))
    include_dirs = [expand_path(d, repo_root) for d in spec.get("include_dirs", [])]
    extra_flags = list(spec.get("extra_flags", []))

    out_ll = os.path.join(work_dir, f"{name}.ll")
    os.makedirs(os.path.dirname(out_ll), exist_ok=True)

    mut = spec.get("mutate")
    mut_dir = os.path.join(work_dir, f"mut_{name}")

    if kind == "header":
        header_path = expand_path(spec["header"], repo_root)
        fn_name = spec["fn"]
        if mut:
            mut_target = expand_path(mut.get("file", spec["header"]), repo_root)
            mut_copy = apply_mutation(mut_target, mut_dir, mut)
            if os.path.abspath(mut_target) == os.path.abspath(header_path):
                header_path = mut_copy
            else:
                include_dirs = [mut_dir] + include_dirs
        cmd = [
            os.path.join(PEQUIV_ROOT, "scripts", "emit-ir.sh"),
            "--header", header_path,
            "--fn", fn_name,
            "--target", target,
            "-o", out_ll,
        ]
    else:
        src_path = expand_path(spec["source"], repo_root)
        if mut:
            mut_target = expand_path(mut.get("file", spec["source"]), repo_root)
            mut_copy = apply_mutation(mut_target, mut_dir, mut)
            if os.path.abspath(mut_target) == os.path.abspath(src_path):
                src_path = mut_copy
            else:
                include_dirs = [mut_dir] + include_dirs
        cmd = [
            os.path.join(PEQUIV_ROOT, "scripts", "emit-fn-ir.sh"),
            "--source", src_path,
            "--target", target,
            "-o", out_ll,
        ]

    for d in defines:
        cmd += ["--define", d]
    for inc in include_dirs:
        cmd += ["--include-dir", inc]
    cmd += extra_flags

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"build '{name}' failed (rc={proc.returncode}):\n{proc.stderr.strip() or proc.stdout.strip()}")
    return out_ll


def parse_verdict(stdout: str) -> str:
    verdict = "Unknown"
    for line in stdout.splitlines():
        m = re.match(r"^verdict:\s*(.+?)\s*$", line)
        if m:
            verdict = m.group(1)
    return verdict


def run_one_check(check: dict, built_ll: dict[str, str], env: dict[str, str]) -> dict:
    t0 = time.monotonic()
    name = check["name"]
    mode = check.get("mode", "checked")
    if mode not in ("smt", "checked"):
        raise RuntimeError(f"check '{name}': invalid mode {mode!r}")

    side_a = check["a"]
    side_b = check["b"]
    if side_a["build"] not in built_ll:
        raise RuntimeError(f"check '{name}': unknown build '{side_a['build']}' on side A")
    if side_b["build"] not in built_ll:
        raise RuntimeError(f"check '{name}': unknown build '{side_b['build']}' on side B")

    file_a = built_ll[side_a["build"]]
    file_b = built_ll[side_b["build"]]
    fn_a = side_a.get("fn", "pequiv_entry")
    fn_b = side_b.get("fn", "pequiv_entry")
    nbytes = int(check["bytes"])
    fuel = int(check.get("fuel", 64))
    timeout = int(check.get("timeout", 60))
    expected = check["expect"]
    expect_prefix = bool(check.get("expect_prefix", False))

    sha_a = sha256_file(file_a)
    sha_b = sha256_file(file_b)

    if mode == "smt":
        cmd = [
            os.path.join(PEQUIV_ROOT, "scripts", "pequiv-check"),
            "--a", file_a, fn_a,
            "--b", file_b, fn_b,
            "--bytes", str(nbytes),
            "--timeout", str(timeout),
        ]
    else:
        cmd = [
            os.path.join(PEQUIV_ROOT, "tools", "check-pair.sh"),
            file_a, fn_a,
            file_b, fn_b,
            str(nbytes),
            str(fuel),
        ]

    proc = subprocess.run(cmd, capture_output=True, text=True, env=env)
    elapsed = round(time.monotonic() - t0, 3)
    verdict = parse_verdict(proc.stdout)
    matched = verdict.startswith(expected) if expect_prefix else (verdict == expected)
    if expected == "Equal (checked)" and proc.returncode != 0:
        matched = False
    if expected == "OracleEqual" and proc.returncode != 0:
        matched = False

    return {
        "name": name,
        "mode": mode,
        "passed": matched,
        "verdict": verdict,
        "expected": expected,
        "exit_code": proc.returncode,
        "elapsed_s": elapsed,
        "contract": {"bytes": nbytes, "alignment": 16, **({"fuel": fuel} if mode == "checked" else {})},
        "side_a": {"build": side_a["build"], "function": fn_a, "sha256": sha_a},
        "side_b": {"build": side_b["build"], "function": fn_b, "sha256": sha_b},
        "raw_output": (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip(),
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Run a declarative PulseEquiv verification suite manifest.")
    ap.add_argument("manifest", help="Path to JSON suite manifest")
    ap.add_argument("--repo-root", help="Repository root for resolving relative paths (default: manifest dir or manifest base_dir)")
    ap.add_argument("--mode", choices=["all", "smt", "checked"], default="all", help="Filter checks by mode")
    ap.add_argument("--filter", help="Run only checks whose name contains this substring")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel check jobs")
    ap.add_argument("--report", help="Write JSON verification suite report to this path")
    ap.add_argument("--quiet", action="store_true", help="Print only failures and summary")
    args = ap.parse_args(argv)

    manifest_path = os.path.abspath(args.manifest)
    with open(manifest_path, "r") as f:
        manifest = json.load(f)

    if manifest.get("schema_version") != 1:
        sys.stderr.write(f"pequiv-suite: unsupported schema_version {manifest.get('schema_version')!r}\n")
        return 1

    if args.repo_root:
        repo_root = os.path.abspath(args.repo_root)
    else:
        base_rel = manifest.get("base_dir", ".")
        repo_root = os.path.normpath(os.path.join(os.path.dirname(manifest_path), base_rel))

    builds_spec = manifest.get("builds", {})
    all_checks = manifest.get("checks", [])

    selected = []
    for c in all_checks:
        c_mode = c.get("mode", "checked")
        if args.mode != "all" and c_mode != args.mode:
            continue
        if args.filter and args.filter not in c.get("name", ""):
            continue
        selected.append(c)

    if not selected:
        sys.stderr.write("pequiv-suite: no checks selected (empty suite is refused)\n")
        return 1

    # Determine only builds referenced by selected checks
    needed_builds = []
    for c in selected:
        for side_key in ("a", "b"):
            bname = c[side_key]["build"]
            if bname not in builds_spec:
                sys.stderr.write(f"pequiv-suite: check '{c['name']}' references unknown build '{bname}'\n")
                return 1
            if bname not in needed_builds:
                needed_builds.append(bname)

    pequiv_rev, pequiv_dirty = git_info(PEQUIV_ROOT)
    repo_rev, repo_dirty = git_info(repo_root)
    env = dict(os.environ)
    if "PEQUIV" not in env:
        env["PEQUIV"] = os.path.join(PEQUIV_ROOT, "build", "pequiv")

    t_start = time.monotonic()
    results = []
    build_error = None

    with tempfile.TemporaryDirectory(prefix="pequiv-suite-") as work_dir:
        built_ll: dict[str, str] = {}
        try:
            for bname in needed_builds:
                built_ll[bname] = emit_build(bname, builds_spec[bname], repo_root, work_dir)
        except Exception as exc:
            build_error = str(exc)

        if build_error is None:
            max_workers = max(1, min(args.jobs, len(selected)))
            with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
                fut_to_idx = {ex.submit(run_one_check, c, built_ll, env): i for i, c in enumerate(selected)}
                ordered = [None] * len(selected)
                for fut in concurrent.futures.as_completed(fut_to_idx):
                    idx = fut_to_idx[fut]
                    ordered[idx] = fut.result()
                results = ordered

    total_elapsed = round(time.monotonic() - t_start, 3)
    passed = sum(1 for r in results if r["passed"])
    failed = len(results) - passed
    ok = (build_error is None) and (failed == 0) and (len(results) > 0)

    if build_error:
        sys.stderr.write(f"FAIL build: {build_error}\n")
    else:
        for r in results:
            if r["passed"]:
                if not args.quiet:
                    print(f"ok   [{r['mode']}] {r['name']}: {r['verdict']} ({r['elapsed_s']:.2f}s)")
            else:
                print(f"FAIL [{r['mode']}] {r['name']}: expected '{r['expected']}', got '{r['verdict']}' (rc={r['exit_code']})")
                for line in r["raw_output"].splitlines()[:12]:
                    print(f"     | {line}")
        print(f"pequiv-suite ({manifest.get('suite', os.path.basename(manifest_path))}): {passed}/{len(results)} passed, {failed} failed ({total_elapsed:.2f}s)")

    if args.report:
        report = {
            "schema_version": 1,
            "suite": manifest.get("suite", os.path.basename(manifest_path)),
            "manifest": manifest_path,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "ok": ok,
            "build_error": build_error,
            "elapsed_s": total_elapsed,
            "summary": {"total": len(results), "passed": passed, "failed": failed},
            "pulse_equiv": {"revision": pequiv_rev, "dirty": pequiv_dirty},
            "repository": {"root": repo_root, "revision": repo_rev, "dirty": repo_dirty},
            "checks": results,
        }
        os.makedirs(os.path.dirname(os.path.abspath(args.report)), exist_ok=True)
        with open(args.report, "w") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")

    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
