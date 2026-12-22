#!/usr/bin/env python3
"""Declarative equivalence-check suite runner for PulseEquiv.

Reads a JSON manifest describing C builds (`emit-ir.sh` / `emit-fn-ir.sh`, with
optional source mutations) and equivalence checks (`smt` via `scripts/pequiv-check`
or `checked` via `tools/check-pair.sh`), compiles fresh IR in an isolated scratch
directory, runs checks in parallel, and atomically writes a machine-readable JSON
report when `--report` is requested.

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


def sha256_tree(dirpath: str, suffix: str) -> str:
    h = hashlib.sha256()
    if os.path.isdir(dirpath):
        rel_files = []
        for root, dirs, files in os.walk(dirpath):
            dirs.sort()
            for name in sorted(files):
                if name.endswith(suffix):
                    full = os.path.join(root, name)
                    if os.path.isfile(full):
                        rel = os.path.relpath(full, dirpath).replace(os.sep, "/")
                        rel_files.append((rel, full))
        for rel, full in sorted(rel_files):
            h.update(rel.encode("utf-8"))
            h.update(b"\0")
            h.update((sha256_file(full) or "").encode("utf-8"))
            h.update(b"\n")
    return h.hexdigest()


def sha256_file(path: str):
    if not path or not os.path.isfile(path):
        return None
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_exe(cmd: str, path: str = None):
    if not cmd:
        return None
    if os.path.sep in cmd or (os.path.altsep and os.path.altsep in cmd):
        return os.path.abspath(cmd) if os.path.isfile(cmd) else None
    return shutil.which(cmd, path=path)


def resolve_z3(env: dict[str, str]):
    z3_env = env.get("Z3_EXE")
    if z3_env:
        if os.path.sep in z3_env or (os.path.altsep and os.path.altsep in z3_env):
            return os.path.abspath(z3_env) if os.path.isfile(z3_env) else None
        return shutil.which(z3_env, path=env.get("PATH"))
    found = shutil.which("z3", path=env.get("PATH"))
    if found:
        return found
    if os.path.isfile("/opt/homebrew/bin/z3"):
        return "/opt/homebrew/bin/z3"
    return None


def z3_identity(env: dict[str, str]):
    z3_path = resolve_z3(env)
    z3_sha = sha256_file(z3_path) if z3_path else None
    z3_ver = None
    if z3_path:
        try:
            r = subprocess.run([z3_path, "--version"], capture_output=True, text=True, check=False, timeout=10)
            if r.returncode == 0:
                z3_ver = r.stdout.strip()
        except (OSError, subprocess.SubprocessError):
            pass
    return z3_path, {"z3_sha256": z3_sha, "z3_version": z3_ver}


def checker_is_fresh(checker_path: str, extra_sources: list[str]) -> bool:
    if not checker_path or not os.path.isfile(checker_path) or not os.access(checker_path, os.X_OK):
        return False
    chk_mtime = os.path.getmtime(checker_path)
    fstar_dir = os.path.join(PEQUIV_ROOT, "proof", "fstar")
    if os.path.isdir(fstar_dir):
        for root, _dirs, files in os.walk(fstar_dir):
            for name in files:
                if name.endswith((".fst", ".fsti")):
                    p = os.path.join(root, name)
                    if os.path.isfile(p) and os.path.getmtime(p) > chk_mtime:
                        return False
        for src in extra_sources:
            if os.path.isfile(src) and os.path.getmtime(src) > chk_mtime:
                return False
    return True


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


def expand_path(raw: str, repo_root: str) -> str:
    s = raw.replace("${REPO_ROOT}", repo_root).replace("${PEQUIV_ROOT}", PEQUIV_ROOT)
    if os.path.isabs(s):
        return os.path.normpath(s)
    return os.path.normpath(os.path.join(repo_root, s))


def apply_mutation_text(src_path: str, mut: dict) -> str:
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
    return mutated


def stage_mutated_file(main_path: str, mut_target: str, mut_text: str, mut_dir: str, include_dirs: list[str]):
    """Stage a mutated file so clang resolves it ahead of the original.

    Returns (new_main_path, new_include_dirs).
    """
    os.makedirs(mut_dir, exist_ok=True)
    main_abs = os.path.abspath(main_path)
    mut_abs = os.path.abspath(mut_target)
    main_dir = os.path.dirname(main_abs)

    if mut_abs == main_abs:
        staged_main = os.path.join(mut_dir, os.path.basename(main_abs))
        with open(staged_main, "w") as f:
            f.write(mut_text)
        # Keep original directory on -I so sibling quoted includes still resolve.
        new_incs = list(include_dirs)
        if main_dir not in [os.path.abspath(d) for d in new_incs]:
            new_incs.append(main_dir)
        return staged_main, new_incs

    # Determine relative placement inside mut_dir:
    # 1) If mut_target lives under main_dir, mirror both main_path and mut_target inside mut_dir
    #    so quoted sibling/subdir includes from main_path pick up the mutated copy first.
    # 2) Otherwise, if mut_target lives under one of include_dirs, mirror its relative path there
    #    and prepend mut_dir to include_dirs.
    # 3) Otherwise place by basename in mut_dir and prepend mut_dir.
    try:
        rel_from_main = os.path.relpath(mut_abs, main_dir)
    except ValueError:
        rel_from_main = None

    if rel_from_main and not rel_from_main.startswith(".."):
        staged_mut = os.path.join(mut_dir, rel_from_main)
        os.makedirs(os.path.dirname(staged_mut), exist_ok=True)
        with open(staged_mut, "w") as f:
            f.write(mut_text)
        staged_main = os.path.join(mut_dir, os.path.basename(main_abs))
        shutil.copyfile(main_abs, staged_main)
        new_incs = [mut_dir] + list(include_dirs)
        if main_dir not in [os.path.abspath(d) for d in new_incs]:
            new_incs.append(main_dir)
        return staged_main, new_incs

    rel_from_inc = None
    for inc in include_dirs:
        inc_abs = os.path.abspath(inc)
        try:
            rel = os.path.relpath(mut_abs, inc_abs)
        except ValueError:
            continue
        if not rel.startswith(".."):
            rel_from_inc = rel
            break

    staged_mut = os.path.join(mut_dir, rel_from_inc if rel_from_inc else os.path.basename(mut_abs))
    os.makedirs(os.path.dirname(staged_mut), exist_ok=True)
    with open(staged_mut, "w") as f:
        f.write(mut_text)
    return main_path, [mut_dir] + list(include_dirs)


ALLOWED_ISA = frozenset({
    "avx512f", "avx512vl", "avx2", "avx", "sse4.2", "sse4.1", "ssse3",
    "bmi", "bmi2", "popcnt", "crc32", "pclmul", "aes", "sha2",
})


def emit_build(idx: int, name: str, spec: dict, repo_root: str, work_dir: str) -> str:
    if not isinstance(spec, dict):
        raise RuntimeError(f"build '{name}': specification must be an object")
    if "extra_flags" in spec:
        raise RuntimeError(f"build '{name}': 'extra_flags' is not supported; use 'defines', 'include_dirs', and 'isa'")
    kind = spec.get("kind")
    if kind not in ("header", "source"):
        raise RuntimeError(f"build '{name}': unsupported kind {kind!r} (expected 'header' or 'source')")
    target = spec["target"]
    defines = list(spec.get("defines", []))
    include_dirs = [expand_path(d, repo_root) for d in spec.get("include_dirs", [])]
    raw_isa = spec.get("isa", [])
    if not isinstance(raw_isa, list) or not all(isinstance(x, str) for x in raw_isa):
        raise RuntimeError(f"build '{name}': 'isa' must be a list of ISA feature names")
    isa_list = []
    for feat in raw_isa:
        if feat not in ALLOWED_ISA:
            raise RuntimeError(f"build '{name}': unsupported isa {feat!r} (allowed: {', '.join(sorted(ALLOWED_ISA))})")
        isa_list.append(feat)

    # Runner owns output paths (internal index), preventing collisions and path traversal.
    out_ll = os.path.join(work_dir, f"build_{idx}.ll")
    mut_dir = os.path.join(work_dir, f"mut_{idx}")
    mut = spec.get("mutate")

    if kind == "header":
        header_path = expand_path(spec["header"], repo_root)
        fn_name = spec["fn"]
        if mut:
            mut_target = expand_path(mut.get("file", spec["header"]), repo_root)
            mut_text = apply_mutation_text(mut_target, mut)
            header_path, include_dirs = stage_mutated_file(header_path, mut_target, mut_text, mut_dir, include_dirs)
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
            mut_text = apply_mutation_text(mut_target, mut)
            src_path, include_dirs = stage_mutated_file(src_path, mut_target, mut_text, mut_dir, include_dirs)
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
    for feat in isa_list:
        cmd += ["--isa", feat]

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"build '{name}' failed (rc={proc.returncode}):\n{proc.stderr.strip() or proc.stdout.strip()}")
    return out_ll


def parse_verdict_strict(stdout: str):
    verdicts = []
    for line in stdout.splitlines():
        m = re.match(r"^verdict:\s*(.+?)\s*$", line)
        if m:
            verdicts.append(m.group(1))
    if len(verdicts) != 1:
        return None, len(verdicts)
    return verdicts[0], 1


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
    if mode == "span":
        if verdict == "Equal (checked, every length)":
            return rc == 0
        if verdict == "Unknown" or verdict.startswith("Unknown ("):
            return rc == 2
        if verdict == "Refused" or verdict.startswith("Refused ("):
            return rc == 3
        return False
    # checked mode (tools/check-pair.sh)
    if verdict == "Equal (checked)":
        return rc == 0
    if verdict == "NotEqual (replayed)":
        return rc == 1
    if verdict == "Unknown" or verdict.startswith("Unknown ("):
        return rc == 2
    if verdict == "Refused" or verdict.startswith("Refused ("):
        return rc == 3
    return False


def is_cacheable_verdict(verdict: str) -> bool:
    if not verdict or verdict.startswith("<") or verdict == "Unknown" or verdict.startswith("Unknown ("):
        return False
    return True


def cache_key_for_check(payload: dict) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def load_cache_entry(cache_dir: str, key: str):
    if not cache_dir:
        return None
    p = os.path.join(cache_dir, f"{key}.json")
    if not os.path.isfile(p):
        return None
    try:
        with open(p, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict) and data.get("cache_schema") == 1 and "verdict" in data and "exit_code" in data:
            return data
    except (OSError, ValueError):
        return None
    return None


def save_cache_entry(cache_dir: str, key: str, data: dict) -> None:
    if not cache_dir:
        return
    os.makedirs(cache_dir, exist_ok=True)
    dst = os.path.join(cache_dir, f"{key}.json")
    fd, tmp = tempfile.mkstemp(prefix=".cache.", dir=cache_dir)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(data, f, sort_keys=True)
            f.write("\n")
        os.replace(tmp, dst)
    except Exception:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


def run_one_check(
    check: dict,
    built_ll: dict[str, str],
    base_env: dict[str, str],
    repo_root: str = ".",
    cache_dir: str = None,
    tool_hashes: dict = None,
) -> dict:
    t0 = time.monotonic()
    name = str(check.get("name", "<unnamed>"))
    mode = check.get("mode", "checked")
    try:
        if mode not in ("smt", "checked", "span"):
            raise RuntimeError(f"invalid mode {mode!r}")
        expected = check.get("expect")
        if not isinstance(expected, str) or not expected.strip():
            raise RuntimeError("expect must be a non-empty string")
        expect_prefix = bool(check.get("expect_prefix", False))

        side_a = check["a"]
        side_b = check["b"]
        file_a = built_ll[side_a["build"]]
        file_b = built_ll[side_b["build"]]
        fn_a = side_a.get("fn", "pequiv_entry")
        fn_b = side_b.get("fn", "pequiv_entry")
        nbytes = int(check.get("bytes", 0)) if mode == "span" else int(check["bytes"])
        fuel = int(check.get("fuel", 64))
        timeout = int(check.get("timeout", 60 if mode == "smt" else 300))

        out_param = check.get("out_param")
        out_bytes = check.get("out_bytes")
        out_init = check.get("out_init")
        out_flags = []
        if out_param is not None or out_bytes is not None or out_init is not None:
            if mode != "checked":
                raise RuntimeError("out_param/out_bytes/out_init are only supported in 'checked' mode")
            if out_param is None or out_bytes is None:
                raise RuntimeError("out_param and out_bytes must be given together")
            out_flags = ["--out-param", str(int(out_param)), "--out-bytes", str(int(out_bytes))]
            if out_init is not None:
                out_flags += ["--out-init", str(out_init)]

        cert_path = None
        cert_sha = None
        if mode == "span":
            if "cert" not in check or not isinstance(check["cert"], str):
                raise RuntimeError("span mode requires a 'cert' path")
            cert_path = expand_path(check["cert"], repo_root)
            cert_sha = sha256_file(cert_path)
            if cert_sha is None:
                raise RuntimeError(f"span certificate not found: {cert_path}")

        sha_a = sha256_file(file_a)
        sha_b = sha256_file(file_b)
        run_env = dict(base_env)
        footprint = run_env.get("PEQUIV_FOOTPRINT", "") if mode == "checked" else ""

        contract = {
            "bytes": nbytes,
            "alignment": 16,
            "shared_input_buffer": True,
            "timeout_s": timeout,
            **({"fuel": fuel, "footprint": footprint or None} if mode == "checked" else {}),
            **({"out_param": int(out_param), "out_bytes": int(out_bytes), "out_init": out_init or "poison"} if out_flags else {}),
            **({"cert": cert_path, "cert_sha256": cert_sha} if mode == "span" else {}),
        }

        ckey = None
        can_use_cache = bool(cache_dir) and not (
            (mode == "checked" and not ((tool_hashes or {}).get("pair_checker_sha256") and (tool_hashes or {}).get("pair_checker_fresh")))
            or (mode == "span" and not ((tool_hashes or {}).get("span_checker_sha256") and (tool_hashes or {}).get("span_checker_fresh")))
            or (mode == "smt" and not ((tool_hashes or {}).get("z3_sha256") or (tool_hashes or {}).get("z3_version")))
        )
        if can_use_cache:
            ckey = cache_key_for_check({
                "mode": mode,
                "sha_a": sha_a,
                "fn_a": fn_a,
                "sha_b": sha_b,
                "fn_b": fn_b,
                "bytes": nbytes,
                "fuel": fuel if mode == "checked" else None,
                "footprint": footprint if mode == "checked" else None,
                "out_flags": out_flags,
                "cert_sha": cert_sha,
                "tools": tool_hashes or {},
            })
            cached = load_cache_entry(cache_dir, ckey)
            if cached is not None:
                verdict_str = cached["verdict"]
                rc = int(cached["exit_code"])
                rc_ok = exit_code_matches_verdict(mode, verdict_str, rc)
                text_ok = verdict_str.startswith(expected) if expect_prefix else (verdict_str == expected)
                return {
                    "name": name,
                    "mode": mode,
                    "passed": rc_ok and text_ok,
                    "cached": True,
                    "verdict": verdict_str,
                    "expected": expected,
                    "exit_code": rc,
                    "elapsed_s": 0.0,
                    "contract": contract,
                    "side_a": {"build": side_a["build"], "function": fn_a, "sha256": sha_a},
                    "side_b": {"build": side_b["build"], "function": fn_b, "sha256": sha_b},
                    "raw_output": cached.get("raw_output", ""),
                }

        if mode == "smt":
            cmd = [
                os.path.join(PEQUIV_ROOT, "scripts", "pequiv-check"),
                "--a", file_a, fn_a,
                "--b", file_b, fn_b,
                "--bytes", str(nbytes),
                "--timeout", str(timeout),
            ]
        elif mode == "span":
            run_env["PEQUIV_TIME_LIMIT"] = str(timeout)
            cmd = [
                os.path.join(PEQUIV_ROOT, "tools", "check-span.sh"),
                file_a, fn_a,
                file_b, fn_b,
                cert_path,
            ]
        else:
            run_env["PEQUIV_TIME_LIMIT"] = str(timeout)
            cmd = [
                os.path.join(PEQUIV_ROOT, "tools", "check-pair.sh"),
                file_a, fn_a,
                file_b, fn_b,
                str(nbytes),
                str(fuel),
            ] + out_flags

        proc = subprocess.run(cmd, capture_output=True, text=True, env=run_env)
        elapsed = round(time.monotonic() - t0, 3)
        verdict, vcount = parse_verdict_strict(proc.stdout)
        raw_out = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
        if verdict is None:
            matched = False
            verdict_str = f"<missing or duplicate verdict lines: {vcount}>"
        else:
            verdict_str = verdict
            rc_ok = exit_code_matches_verdict(mode, verdict, proc.returncode)
            text_ok = verdict.startswith(expected) if expect_prefix else (verdict == expected)
            matched = rc_ok and text_ok
            if cache_dir and ckey and rc_ok and is_cacheable_verdict(verdict_str):
                save_cache_entry(cache_dir, ckey, {
                    "cache_schema": 1,
                    "verdict": verdict_str,
                    "exit_code": proc.returncode,
                    "raw_output": raw_out,
                })

        return {
            "name": name,
            "mode": mode,
            "passed": matched,
            "cached": False,
            "verdict": verdict_str,
            "expected": expected,
            "exit_code": proc.returncode,
            "elapsed_s": elapsed,
            "contract": contract,
            "side_a": {"build": side_a["build"], "function": fn_a, "sha256": sha_a},
            "side_b": {"build": side_b["build"], "function": fn_b, "sha256": sha_b},
            "raw_output": raw_out,
        }
    except Exception as exc:
        elapsed = round(time.monotonic() - t0, 3)
        return {
            "name": name,
            "mode": mode,
            "passed": False,
            "cached": False,
            "verdict": "<runner error>",
            "expected": check.get("expect"),
            "exit_code": -1,
            "elapsed_s": elapsed,
            "error": str(exc),
            "raw_output": str(exc),
        }


def write_text_atomic(path: str, text: str) -> None:
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".pequiv-md.", dir=parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        os.replace(tmp_path, abs_path)
    except Exception:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
        raise


def format_markdown_summary(suite_name: str, ok: bool, results: list, total_elapsed: float, error_msg) -> str:
    passed = sum(1 for r in results if r["passed"])
    cached = sum(1 for r in results if r.get("cached"))
    status = "PASS" if ok else "FAIL"
    lines = [
        f"## PulseEquiv Suite: `{suite_name}` — **{status}**",
        "",
        f"- Passed: **{passed}/{len(results)}** (cached: {cached}, elapsed: {total_elapsed:.2f}s)",
    ]
    if error_msg:
        lines += ["", f"> Error: `{error_msg}`"]
    lines += [
        "",
        "| Check | Mode | Verdict | Expected | Status | Time |",
        "| --- | --- | --- | --- | --- | ---: |",
    ]
    for r in results:
        st = "PASS" if r["passed"] else "FAIL"
        if r.get("cached"):
            st += " (cached)"
        lines.append(
            f"| `{r['name']}` | `{r['mode']}` | `{r['verdict']}` | `{r['expected']}` | {st} | {r['elapsed_s']:.2f}s |"
        )
    lines.append("")
    return "\n".join(lines)


def write_report_atomic(path: str, report: dict) -> None:
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".pequiv-report.", dir=parent)
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")
        os.replace(tmp_path, abs_path)
    except Exception:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
        raise


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Run a declarative PulseEquiv verification suite manifest.")
    ap.add_argument("manifest", help="Path to JSON suite manifest")
    ap.add_argument("--repo-root", help="Repository root for resolving relative paths")
    ap.add_argument("--mode", choices=["all", "smt", "checked", "span"], default="all", help="Filter checks by mode")
    ap.add_argument("--filter", help="Run only checks whose name contains this substring")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel check jobs")
    ap.add_argument("--cache-dir", help="Cache deterministic verdicts keyed by IR & checker SHA-256")
    ap.add_argument("--report", help="Write JSON verification suite report atomically to this path")
    ap.add_argument("--markdown", help="Write Markdown PR summary table atomically to this path")
    ap.add_argument("--quiet", action="store_true", help="Print only failures and summary")
    args = ap.parse_args(argv)

    t_start = time.monotonic()
    manifest_path = os.path.abspath(args.manifest)
    pequiv_rev, pequiv_dirty = git_info(PEQUIV_ROOT)
    env = dict(os.environ)
    def _pick_exe(rel_build, rel_bin):
        p_build = os.path.join(PEQUIV_ROOT, rel_build)
        p_bin = os.path.join(PEQUIV_ROOT, rel_bin)
        if os.path.isfile(p_build) and os.access(p_build, os.X_OK):
            return p_build
        if os.path.isfile(p_bin) and os.access(p_bin, os.X_OK):
            return p_bin
        return p_build

    default_pequiv = _pick_exe(os.path.join("build", "pequiv"), os.path.join("bin", "pequiv"))
    if "PEQUIV" not in env:
        env["PEQUIV"] = default_pequiv
    resolved_pequiv = resolve_exe(env["PEQUIV"])
    pair_checker = _pick_exe(os.path.join("build", "pair-checker"), os.path.join("bin", "pair-checker"))
    span_checker = _pick_exe(os.path.join("build", "span-checker"), os.path.join("bin", "span-checker"))

    suite_name = os.path.basename(manifest_path)
    repo_root = os.path.dirname(manifest_path)
    repo_rev, repo_dirty = "unknown", None
    selected = []
    results = []
    error_msg = None

    try:
        with open(manifest_path, "r") as f:
            manifest = json.load(f)
        suite_name = manifest.get("suite", suite_name)
        if manifest.get("schema_version") != 1:
            raise RuntimeError(f"unsupported schema_version {manifest.get('schema_version')!r}")

        if args.repo_root:
            repo_root = os.path.abspath(args.repo_root)
        else:
            base_rel = manifest.get("base_dir", ".")
            repo_root = os.path.normpath(os.path.join(os.path.dirname(manifest_path), base_rel))
        repo_rev, repo_dirty = git_info(repo_root)

        builds_spec = manifest.get("builds", {})
        all_checks = manifest.get("checks", [])

        for c in all_checks:
            c_mode = c.get("mode", "checked")
            if args.mode != "all" and c_mode != args.mode:
                continue
            if args.filter and args.filter not in c.get("name", ""):
                continue
            selected.append(c)

        if not selected:
            raise RuntimeError("no checks selected (empty suite is refused)")

        needed_builds = []
        for c in selected:
            for side_key in ("a", "b"):
                bname = c[side_key]["build"]
                if not isinstance(bname, str) or not bname:
                    raise RuntimeError(f"check '{c.get('name')}' has empty build name")
                if bname not in builds_spec:
                    raise RuntimeError(f"check '{c.get('name')}' references unknown build '{bname}'")
                if bname not in needed_builds:
                    needed_builds.append(bname)

        with tempfile.TemporaryDirectory(prefix="pequiv-suite-") as work_dir:
            built_ll: dict[str, str] = {}
            for bidx, bname in enumerate(needed_builds):
                built_ll[bname] = emit_build(bidx, bname, builds_spec[bname], repo_root, work_dir)

            has_smt = any(c.get("mode", "checked") == "smt" for c in selected)
            if has_smt:
                z3_path, z3_id = z3_identity(env)
                if z3_path:
                    env["Z3_EXE"] = z3_path
            else:
                z3_id = {}
            pair_fresh = checker_is_fresh(
                pair_checker,
                [
                    os.path.join(PEQUIV_ROOT, "tools", "driver.ml"),
                    os.path.join(PEQUIV_ROOT, "tools", "lrat_trim.ml"),
                ],
            )
            span_fresh = checker_is_fresh(
                span_checker,
                [
                    os.path.join(PEQUIV_ROOT, "tools", "span-driver.ml"),
                    os.path.join(PEQUIV_ROOT, "tools", "lrat_trim.ml"),
                    os.path.join(PEQUIV_ROOT, "tools", "cert_parse.ml"),
                ],
            )
            tool_hashes = {
                "smt_pequiv_sha256": sha256_file(resolved_pequiv),
                "smt_check_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "scripts", "pequiv-check")),
                **z3_id,
                "checked_pequiv_sha256": sha256_file(default_pequiv),
                "pair_checker_sha256": sha256_file(pair_checker),
                "pair_checker_fresh": pair_fresh,
                "driver_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "tools", "driver.ml")),
                "check_pair_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "tools", "check-pair.sh")),
                "check_span_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "tools", "check-span.sh")),
                "span_checker_sha256": sha256_file(span_checker),
                "span_checker_fresh": span_fresh,
                "span_driver_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "tools", "span-driver.ml")),
                "cert_parse_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "tools", "cert_parse.ml")),
                "lrat_trim_sha256": sha256_file(os.path.join(PEQUIV_ROOT, "tools", "lrat_trim.ml")),
                "fstar_proofs_sha256": sha256_tree(os.path.join(PEQUIV_ROOT, "proof", "fstar"), ".fst"),
                "fstar_iface_sha256": sha256_tree(os.path.join(PEQUIV_ROOT, "proof", "fstar"), ".fsti"),
            }
            max_workers = max(1, min(args.jobs, len(selected)))
            with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
                fut_to_idx = {
                    ex.submit(run_one_check, c, built_ll, env, repo_root, args.cache_dir, tool_hashes): i
                    for i, c in enumerate(selected)
                }
                ordered = [None] * len(selected)
                for fut in concurrent.futures.as_completed(fut_to_idx):
                    idx = fut_to_idx[fut]
                    ordered[idx] = fut.result()
                results = ordered
    except Exception as exc:
        error_msg = str(exc)

    total_elapsed = round(time.monotonic() - t_start, 3)
    passed = sum(1 for r in results if r["passed"])
    failed = len(results) - passed
    not_run = max(0, len(selected) - len(results))
    ok = (error_msg is None) and (failed == 0) and (not_run == 0) and (len(results) > 0)

    if error_msg:
        sys.stderr.write(f"FAIL suite: {error_msg}\n")
    else:
        for r in results:
            if r["passed"]:
                if not args.quiet:
                    tag = " [cached]" if r.get("cached") else ""
                    print(f"ok   [{r['mode']}] {r['name']}: {r['verdict']} ({r['elapsed_s']:.2f}s){tag}")
            else:
                print(f"FAIL [{r['mode']}] {r['name']}: expected '{r['expected']}', got '{r['verdict']}' (rc={r['exit_code']})")
                for line in r["raw_output"].splitlines()[:12]:
                    print(f"     | {line}")
        print(f"pequiv-suite ({suite_name}): {passed}/{len(results)} passed, {failed} failed ({total_elapsed:.2f}s)")

    if args.report:
        report = {
            "schema_version": 1,
            "suite": suite_name,
            "manifest": manifest_path,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "ok": ok,
            "error": error_msg,
            "elapsed_s": total_elapsed,
            "summary": {
                "selected": len(selected),
                "executed": len(results),
                "passed": passed,
                "failed": failed,
                "not_run": not_run,
            },
            "pulse_equiv": {
                "revision": pequiv_rev,
                "dirty": pequiv_dirty,
                "pequiv_bin": resolved_pequiv,
                "pequiv_sha256": sha256_file(resolved_pequiv),
                "pair_checker_sha256": sha256_file(pair_checker),
            },
            "repository": {"root": repo_root, "revision": repo_rev, "dirty": repo_dirty},
            "checks": results,
        }
        write_report_atomic(args.report, report)

    if args.markdown:
        write_text_atomic(args.markdown, format_markdown_summary(suite_name, ok, results, total_elapsed, error_msg))

    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
