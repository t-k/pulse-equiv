#!/usr/bin/env python3
"""Print the PICT rows of verification/pict/tbl.tsv as F* assertions for PEquiv.Sem.TestTbl.

    python3 test/gen-tbl-pict.py verification/pict/tbl.tsv

Each row runs ITbl through PEquiv.Sem.exec_instr (`run` in PEquiv.Sem.TestTbl) on tables of
distinct bytes and an index chosen by INDEX, with one poison lane placed by POISON, and states
the expected lanes, computed here from the documented behaviour: the byte at the index in the
tables put end to end, 0 past their end, and poison in every lane if any operand lane is poison.
The defined rows agree with the native rows in the same module (test/gen-tbl-rows.c)."""
import sys

FIELDS = ["TABLES", "LANES", "INDEX", "POISON"]


def index_lanes(kind, n, lanes):
    size = 16 * n
    if kind == "inside":
        # Both edges of the tables, then a spread of positions inside.
        xs = [0, size - 1] + [(7 * i + 3) % size for i in range(lanes - 2)]
    elif kind == "past_end":
        xs = [size, 127] + [size + (5 * i) % (128 - size) for i in range(lanes - 2)]
    elif kind == "high":
        xs = [128, 255] + [128 + (11 * i) % 128 for i in range(lanes - 2)]
    else:
        raise SystemExit(f"gen-tbl-pict.py: unknown INDEX {kind}")
    return xs


def sval_list(xs, poison_at=None):
    return "[" + "; ".join("None" if i == poison_at else f"Some {x}" for i, x in enumerate(xs)) + "]"


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: gen-tbl-pict.py TABLE.tsv")
    with open(sys.argv[1], encoding="utf-8") as f:
        lines = [l.rstrip("\n").split("\t") for l in f if l.strip()]
    if lines[0] != FIELDS:
        raise SystemExit(f"gen-tbl-pict.py: expected the columns {FIELDS}, got {lines[0]}")
    out = []
    for k, row in enumerate(lines[1:]):
        n, lanes, kind, poison = int(row[0]), int(row[1]), row[2], row[3]
        if n not in (1, 2, 3, 4) or lanes not in (8, 16):
            raise SystemExit(f"gen-tbl-pict.py: bad row {row}")
        table = [(151 * i + 7) % 256 for i in range(16 * n)]
        idx = index_lanes(kind, n, lanes)
        tables = []
        for t in range(n):
            chunk = table[16 * t:16 * t + 16]
            at = 5 if (poison == "table_first" and t == 0) or (poison == "table_last" and t == n - 1) else None
            tables.append(f"VVec {sval_list(chunk, at)}")
        index = f"VVec {sval_list(idx, 3 if poison == 'index' else None)}"
        if poison == "none":
            want = [table[j] if j < 16 * n else 0 for j in idx]
            result = sval_list(want)
        elif poison in ("table_first", "table_last", "index"):
            result = "[" + "; ".join(["None"] * lanes) + "]"
        else:
            raise SystemExit(f"gen-tbl-pict.py: unknown POISON {poison}")
        out.append(f"(* {k + 1}: {n} tables, {lanes} lanes, {kind}, poison {poison} *)")
        out.append(f"let pict{k + 1}_tables : list value = [{'; '.join(tables)}]")
        out.append(f"let pict{k + 1}_index : value = {index}")
        out.append(f"let _ = assert_norm (lanes_of_run pict{k + 1}_tables pict{k + 1}_index (TVec {lanes} 8) == Some {result})")
    print("\n".join(out))


if __name__ == "__main__":
    main()
