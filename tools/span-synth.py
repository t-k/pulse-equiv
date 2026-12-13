#!/usr/bin/env python3
"""Synthesize and verify a Span-mode certificate (.cert.fst) for two loop functions.

Uses `build/pequiv fstar` to inspect the exact F* IR block indices, live registers,
phi induction variables, end pointers, and stride masks, generates a candidate
`PEquiv.Span.Thm.cert`, and verifies it via `tools/check-span.sh`.

SOUNDNESS: The synthesized certificate is completely untrusted. Equivalence for every
buffer length holds ONLY when `tools/check-span.sh` succeeds (`Equal (checked, every length)`).
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

PEQUIV_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def run_fstar_dump(ll_path: str, fn_name: str, pequiv_bin: str) -> str:
    r = subprocess.run([pequiv_bin, "fstar", "--fn", ll_path, fn_name], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"pequiv fstar failed for {ll_path}:{fn_name}: {r.stderr.strip()}")
    return r.stdout


def parse_fstar_blocks(text: str):
    """Parse blocks, phis, body instructions, and terminators from `pequiv fstar` output."""
    m = re.search(r"blocks\s*=\s*\[(.*)\]\s*\}\s*$", text, re.S)
    if not m:
        raise RuntimeError("could not locate blocks in pequiv fstar output")
    body = m.group(1)

    # Split top-level block records `{ phis = ...; body = ...; term = ... }`
    blocks = []
    i = 0
    n = len(body)
    while i < n:
        if body[i] != "{":
            i += 1
            continue
        depth = 0
        start = i
        while i < n:
            if body[i] == "{":
                depth += 1
            elif body[i] == "}":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        blk_txt = body[start:i]
        idx = len(blocks)

        # Phis
        phis = []
        for pm in re.finditer(r"\{\s*phi_dst\s*=\s*(\d+);\s*phi_ty\s*=\s*(\(TInt \d+\)|TPtr|\(TVec \d+ \d+\));", blk_txt):
            phis.append({"dst": int(pm.group(1)), "ty": pm.group(2).strip("()")})

        # Body instructions (lines inside body = [ ... ];), splitting only at top-level ';'
        bm = re.search(r"body\s*=\s*\[(.*?)\];\s*term\s*=", blk_txt, re.S)
        instrs = []
        if bm:
            cur = []
            d_paren = d_brace = d_brack = 0
            for ch in bm.group(1):
                if ch == "(":
                    d_paren += 1
                elif ch == ")":
                    d_paren -= 1
                elif ch == "{":
                    d_brace += 1
                elif ch == "}":
                    d_brace -= 1
                elif ch == "[":
                    d_brack += 1
                elif ch == "]":
                    d_brack -= 1
                if ch == ";" and d_paren == 0 and d_brace == 0 and d_brack == 0:
                    s = "".join(cur).strip()
                    if s:
                        instrs.append(s)
                    cur = []
                else:
                    cur.append(ch)
            s = "".join(cur).strip()
            if s:
                instrs.append(s)

        # Terminator successors
        tm = re.search(r"term\s*=\s*(.*?)\s*\}$", blk_txt, re.S)
        term = tm.group(1).strip() if tm else ""
        succs = []
        m_br = re.match(r"TBr\s+(\d+)", term)
        m_cbr = re.match(r"TCondBr\s+.*?\s+(\d+)\s+(\d+)$", term)
        if m_br:
            succs = [int(m_br.group(1))]
        elif m_cbr:
            succs = [int(m_cbr.group(1)), int(m_cbr.group(2))]
        elif term.startswith("TSwitch"):
            m_def = re.search(r"TSwitch\s+\S+\s+(?:\([^)]+\)|\S+)\s+(\d+)\s+\[(.*)\]", term)
            if m_def:
                succs.append(int(m_def.group(1)))
                for cm in re.finditer(r"\(\d+,\s*(\d+)\)", m_def.group(2)):
                    t = int(cm.group(1))
                    if t not in succs:
                        succs.append(t)

        blocks.append({"index": idx, "phis": phis, "instrs": instrs, "term": term, "succs": succs})
    return blocks


def find_natural_loops(blocks):
    n = len(blocks)
    succs = {b["index"]: b["succs"] for b in blocks}
    reachable = set()
    stack = [0]
    while stack:
        u = stack.pop()
        if u in reachable:
            continue
        reachable.add(u)
        for v in succs.get(u, []):
            if v not in reachable:
                stack.append(v)
    preds = {i: [] for i in reachable}
    for u in reachable:
        for v in succs.get(u, []):
            if v in reachable:
                preds[v].append(u)
    dom = {u: ({0} if u == 0 else set(reachable)) for u in reachable}
    changed = True
    while changed:
        changed = False
        for u in reachable:
            if u == 0:
                continue
            nd = (set.intersection(*(dom[p] for p in preds[u])) | {u}) if preds[u] else {u}
            if nd != dom[u]:
                dom[u] = nd
                changed = True
    headers = sorted({v for u in reachable for v in succs.get(u, []) if v in dom[u]})
    return headers


def analyze_side(blocks):
    """Identify each loop header, its live registers (excluding params 0 and 1), and their roles."""
    # Map every defined register -> (block_idx, kind, ty, extra)
    defs = {0: (0, "param_ptr", "TPtr", None), 1: (0, "param_n", "TInt 64", None)}
    for b in blocks:
        for p in b["phis"]:
            defs[p["dst"]] = (b["index"], "phi", p["ty"], None)
        for ins in b["instrs"]:
            m_gepv = re.match(r"IGepV\s+(\d+)\s+\S+\s+\S+\s+\(OReg 0\)\s+\(TInt 64\)\s+\(OReg 1\)", ins)
            if m_gepv:
                defs[int(m_gepv.group(1))] = (b["index"], "end_ptr", "TPtr", None)
                continue
            m_and = re.match(r"IBin\s+(\d+)\s+And\s+\([^)]+\)\s+\(TInt 64\)\s+\(OReg 1\)\s+\(OInt (\d+)\)", ins)
            if m_and:
                defs[int(m_and.group(1))] = (b["index"], "masked_n", "TInt 64", int(m_and.group(2)))
                continue
            m_any = re.match(r"I\w+\s+(\d+)\b", ins)
            if m_any:
                dst = int(m_any.group(1))
                ty = "TPtr" if ins.startswith(("IGep ", "IGepV ")) else "TInt 64"
                defs[dst] = (b["index"], "other", ty, ins)

    headers = find_natural_loops(blocks)
    loops = []
    for h in headers:
        b = blocks[h]
        # Collect registers used in header (and blocks reachable from header without returning to 0)
        used = set()
        for ins in b["instrs"]:
            for rm in re.finditer(r"OReg\s+(\d+)", ins):
                used.add(int(rm.group(1)))
        for rm in re.finditer(r"OReg\s+(\d+)", b["term"]):
            used.add(int(rm.group(1)))

        # Estimate window width from loads in header
        width = 1
        for ins in b["instrs"]:
            ml = re.match(r"ILoad\s+\d+\s+\(TVec\s+(\d+)\s+(\d+)\)", ins)
            if ml:
                width = max(width, (int(ml.group(1)) * int(ml.group(2))) // 8)
            ms = re.match(r"ILoad\s+\d+\s+\(TInt\s+(\d+)\)", ins)
            if ms:
                width = max(width, max(1, int(ms.group(1)) // 8))

        live = []
        phi_dsts = {p["dst"] for p in b["phis"]}
        # Include any non-param register defined in an earlier block and used in this header
        for r in sorted(used):
            if r in (0, 1) or r in phi_dsts:
                continue
            if r in defs and defs[r][0] < h and defs[r][1] in ("end_ptr", "masked_n"):
                live.append({"reg": r, "ty": defs[r][2], "role": defs[r][1], "extra": defs[r][3]})
        # Include header phis (induction index or pointer)
        for p in b["phis"]:
            role = "idx_phi" if p["ty"] == "TInt 64" else ("ptr_phi" if p["ty"] == "TPtr" else "other_phi")
            live.append({"reg": p["dst"], "ty": p["ty"], "role": role, "extra": None})
        live.sort(key=lambda x: x["reg"])
        loops.append({"blk": h, "live": live, "width": width})
    return loops


def synth_cut(cut_name: str, loop_a: dict, loop_b: dict, width_override=None) -> str:
    """Emit one F* `cut` record relating loop_a and loop_b."""
    # Invariant register numbering:
    #   0 = N
    #   1..len(live_a) = side A's live registers
    #   1+len(live_a).. = side B's live registers
    inv_reg_a = {}
    inv_reg_b = {}
    next_r = 1
    for item in loop_a["live"]:
        inv_reg_a[item["reg"]] = (next_r, item)
        next_r += 1
    for item in loop_b["live"]:
        inv_reg_b[item["reg"]] = (next_r, item)
        next_r += 1

    inv_ins = []
    conds = []

    def alloc_reg():
        nonlocal next_r
        r = next_r
        next_r += 1
        return r

    def offset_of(reg_id: int, item: dict) -> int:
        if item["ty"] == "TPtr":
            r = alloc_reg()
            inv_ins.append(f"IBitcast {r} TPtr (OReg {reg_id}) (TInt 64)")
            return r
        return reg_id

    # Locate primary progress variable (idx_phi or ptr_phi) on each side
    prog_a = next(((rid, it) for rid, it in inv_reg_a.values() if it["role"] in ("idx_phi", "ptr_phi")), None)
    prog_b = next(((rid, it) for rid, it in inv_reg_b.values() if it["role"] in ("idx_phi", "ptr_phi")), None)
    if prog_a is None or prog_b is None:
        raise RuntimeError(f"{cut_name}: could not identify induction register on both sides")

    off_a = offset_of(prog_a[0], prog_a[1])
    off_b = offset_of(prog_b[0], prog_b[1])

    # End pointers equal N
    for rid, it in list(inv_reg_a.values()) + list(inv_reg_b.values()):
        if it["role"] == "end_ptr":
            ep_off = offset_of(rid, it)
            c = alloc_reg()
            inv_ins.append(f"ICmp {c} Eq fl0 (TInt 64) (OReg {ep_off}) (OReg 0)")
            conds.append(c)
        elif it["role"] == "masked_n":
            m = alloc_reg()
            inv_ins.append(f"IBin {m} And fl0 (TInt 64) (OReg 0) (OInt {it['extra']})")
            c = alloc_reg()
            inv_ins.append(f"ICmp {c} Eq fl0 (TInt 64) (OReg {rid}) (OReg {m})")
            conds.append(c)

    # Progress offsets equal on both sides
    c_eq = alloc_reg()
    inv_ins.append(f"ICmp {c_eq} Eq fl0 (TInt 64) (OReg {off_a}) (OReg {off_b})")
    conds.append(c_eq)

    width = width_override if width_override is not None else max(loop_a["width"], loop_b["width"])

    # Bounds and rank: off_a < N (and if width > 1, N - off_a > width - 1)
    rank = alloc_reg()
    inv_ins.append(f"IBin {rank} Sub fl0 (TInt 64) (OReg 0) (OReg {off_a})")

    if width == 1:
        c_lt = alloc_reg()
        inv_ins.append(f"ICmp {c_lt} Ult fl0 (TInt 64) (OReg {off_a}) (OReg 0)")
        conds.append(c_lt)
    else:
        c_le = alloc_reg()
        inv_ins.append(f"ICmp {c_le} Ule fl0 (TInt 64) (OReg {off_a}) (OReg 0)")
        conds.append(c_le)
        c_rem = alloc_reg()
        inv_ins.append(f"ICmp {c_rem} Ugt fl0 (TInt 64) (OReg {rank}) (OInt {width - 1})")
        conds.append(c_rem)

    # Conjoin all conditions
    cur_c = conds[0]
    for nxt in conds[1:]:
        ac = alloc_reg()
        inv_ins.append(f"IBin {ac} And fl0 (TInt 1) (OReg {cur_c}) (OReg {nxt})")
        cur_c = ac

    def fmt_live(items):
        return "; ".join(f"({it['reg']}, {it['ty']})" for it in items)

    inv_body = ";\n    ".join(inv_ins)
    return (
        f"let {cut_name} : cut = {{\n"
        f"  blk_a = {loop_a['blk']}; blk_b = {loop_b['blk']};\n"
        f"  live_a = [{fmt_live(loop_a['live'])}];\n"
        f"  live_b = [{fmt_live(loop_b['live'])}];\n"
        f"  width = {width};\n"
        f"  inv = [\n"
        f"    {inv_body}];\n"
        f"  inv_reg = {cur_c}; rank_reg = {rank}; org_reg = {off_a};\n"
        f"}}\n"
    )


def synthesize_cert(file_a: str, fn_a: str, file_b: str, fn_b: str, pequiv_bin: str, width_override=None) -> str:
    blocks_a = parse_fstar_blocks(run_fstar_dump(file_a, fn_a, pequiv_bin))
    blocks_b = parse_fstar_blocks(run_fstar_dump(file_b, fn_b, pequiv_bin))
    loops_a = analyze_side(blocks_a)
    loops_b = analyze_side(blocks_b)

    if not loops_a or not loops_b:
        raise RuntimeError(f"expected at least one loop on both sides (found A={len(loops_a)}, B={len(loops_b)})")
    if len(loops_a) != len(loops_b):
        raise RuntimeError(f"loop count mismatch (A={len(loops_a)}, B={len(loops_b)}); manual certificate required")

    parts = [
        "(* Synthesized Span-mode certificate (untrusted until verified by tools/check-span.sh). *)\n",
        "let fl0 : flags = { nuw = false; nsw = false; exact = false; disjoint = false; nneg = false; samesign = false }\n\n",
    ]
    cut_names = []
    for i, (la, lb) in enumerate(zip(loops_a, loops_b)):
        cname = f"cut_{i}"
        cut_names.append(cname)
        parts.append(synth_cut(cname, la, lb, width_override=width_override))
        parts.append("\n")

    parts.append(f"let cert : PEquiv.Span.Thm.cert = {{ cuts = [{'; '.join(cut_names)}]; entry_width = 0; budget = 64 }}\n")
    return "".join(parts)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Synthesize and verify a Span-mode .cert.fst certificate.")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--width", type=int, help="Override candidate window width in bytes")
    ap.add_argument("--out", help="Write verified (or --dry-run) certificate to this file")
    ap.add_argument("--dry-run", action="store_true", help="Print synthesized candidate without running check-span.sh")
    args = ap.parse_args(argv)

    pequiv_bin = os.environ.get("PEQUIV", os.path.join(PEQUIV_ROOT, "build", "pequiv"))
    cert_text = synthesize_cert(args.a[0], args.a[1], args.b[0], args.b[1], pequiv_bin, width_override=args.width)

    if args.dry_run:
        if args.out:
            with open(args.out, "w") as f:
                f.write(cert_text)
        else:
            sys.stdout.write(cert_text)
        return 0

    with tempfile.TemporaryDirectory(prefix="pequiv-span-synth-") as tmp:
        cert_path = os.path.join(tmp, "synth.cert.fst")
        with open(cert_path, "w") as f:
            f.write(cert_text)
        cmd = [
            os.path.join(PEQUIV_ROOT, "tools", "check-span.sh"),
            args.a[0], args.a[1],
            args.b[0], args.b[1],
            cert_path,
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        sys.stdout.write(proc.stdout)
        if proc.stderr:
            sys.stderr.write(proc.stderr)
        if proc.returncode == 0 and "verdict: Equal (checked, every length)" in proc.stdout:
            if args.out:
                with open(args.out, "w") as f:
                    f.write(cert_text)
            return 0
        return proc.returncode if proc.returncode != 0 else 1


if __name__ == "__main__":
    sys.exit(main())
