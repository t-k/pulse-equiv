#!/usr/bin/env python3
"""Build one function pair from a row of verification/pict/gep.tsv.

    gen-gep-case.py ELEM INDEX SIGN FLAGS ALIGN BASE REL OUT_A OUT_B

Each module has @f(ptr %p, i8 %b) returning ELEM and reads a 48-byte buffer. A takes the element
of type ELEM (i8 .. i128, s bytes) at index v from q0 = p + BASE (+ 2s when SIGN is negative):
v is b & 1 (nonneg) or b | -2 (negative, so -2 or -1), held in an INDEX-typed value (sign-extended
from i8). Its getelementptr carries FLAGS (none, inbounds, inbounds nuw) and its load has ALIGN
(one: 1, natural: s, sixteen: 16). Either way the element is at BASE or BASE + s.
B reads the same element through an i8 getelementptr by BASE + (b & 1) * s, worked out in i64,
and an align 1 load; REL off moves B one byte further.

Prints the verdict the checked path must give. It is worked out from the row and also computed by
running both sides on both parities of b under LLVM's rules (the index sign-extended to 64 bits,
then multiplied by s: nuw forbids unsigned wrap of the product and of the sum; inbounds keeps the
result inside the buffer; a load is undefined unless its address, with the buffer at an address
aligned to 16, is a multiple of its alignment, and unless its bytes are in the buffer); the script
fails if they differ.
"""
import sys

BYTES = 48
SIZES = {"i8": 1, "i16": 2, "i32": 4, "i64": 8, "i128": 16}
INDEX_BITS = {"i8": 8, "i32": 32, "i64": 64}


def expected(elem, sign, flags, align, base, rel):
    s = SIZES[elem]
    a = {"one": 1, "natural": s, "sixteen": 16}[align]
    if rel == "off":
        return "NotEqual (replayed)"       # B reads other bytes
    if flags == "inbounds_nuw" and sign == "negative":
        return "NotEqual (replayed)"       # the sign-extended index wraps unsigned: poison pointer
    if base % a != 0 or (base + s) % a != 0:
        return "NotEqual (replayed)"       # one of the two elements is misaligned
    return "Equal (checked)"


# ---- both sides under LLVM's rules, for the cross-check ----

UB = "ub"
MASK64 = (1 << 64) - 1


def run_a(elem, index, sign, flags, align, base, b):
    s = SIZES[elem]
    a = {"one": 1, "natural": s, "sixteen": 16}[align]
    q0 = base + (2 * s if sign == "negative" else 0)
    v8 = (b & 1) if sign == "nonneg" else (b | 0xFE)           # an i8 pattern
    v = v8 - 256 if v8 >= 128 else v8                         # sign-extended (to INDEX, then to 64 bits)
    assert INDEX_BITS[index] >= 8
    inbounds = flags in ("inbounds", "inbounds_nuw")
    nuw = flags == "inbounds_nuw"
    product = v * s
    if inbounds and not (-(1 << 63) <= product < (1 << 63)):
        return UB                                             # mul nsw
    if nuw and (v & MASK64) * s > MASK64:
        return UB                                             # mul nuw
    if nuw and q0 + ((v * s) & MASK64) > MASK64:
        return UB                                             # add nuw of the address
    r = (q0 + product) & MASK64
    if inbounds and not (0 <= q0 + product <= BYTES):
        return UB
    if r % a != 0 or r + s > BYTES:
        return UB
    return ("bytes", r, s)


def run_b(elem, base, rel, b):
    s = SIZES[elem]
    r = base + (b & 1) * s + (1 if rel == "off" else 0)
    if r + s > BYTES:
        return UB
    return ("bytes", r, s)


def computed(elem, index, sign, flags, align, base, rel):
    for b in (0, 1):
        ra = run_a(elem, index, sign, flags, align, base, b)
        if ra == UB or ra != run_b(elem, base, rel, b):
            return "NotEqual (replayed)"
    return "Equal (checked)"


# ---- the modules ----

def module_a(elem, index, sign, flags, align, base):
    s = SIZES[elem]
    a = {"one": 1, "natural": s, "sixteen": 16}[align]
    q0 = base + (2 * s if sign == "negative" else 0)
    lines = ['target datalayout = "e"', "", f"define {elem} @f(ptr %p, i8 %b) {{",
             f"  %q0 = getelementptr inbounds i8, ptr %p, i64 {q0}"]
    lines.append("  %v = and i8 %b, 1" if sign == "nonneg" else "  %v = or i8 %b, -2")
    idx = "%v"
    if index != "i8":
        lines.append(f"  %i = sext i8 %v to {index}")
        idx = "%i"
    fl = {"none": "", "inbounds": "inbounds ", "inbounds_nuw": "inbounds nuw "}[flags]
    lines.append(f"  %q = getelementptr {fl}{elem}, ptr %q0, {index} {idx}")
    lines.append(f"  %x = load {elem}, ptr %q, align {a}")
    lines.append(f"  ret {elem} %x")
    lines.append("}")
    return "\n".join(lines) + "\n"


def module_b(elem, base, rel):
    s = SIZES[elem]
    k = s.bit_length() - 1
    off = base + (1 if rel == "off" else 0)
    return "\n".join([
        'target datalayout = "e"', "", f"define {elem} @f(ptr %p, i8 %b) {{",
        "  %j = and i8 %b, 1",
        "  %z = zext i8 %j to i64",
        f"  %o0 = shl i64 %z, {k}",
        f"  %o = add i64 %o0, {off}",
        "  %q = getelementptr inbounds i8, ptr %p, i64 %o",
        f"  %x = load {elem}, ptr %q, align 1",
        f"  ret {elem} %x",
        "}"]) + "\n"


def main():
    if len(sys.argv) != 10:
        raise SystemExit("usage: gen-gep-case.py ELEM INDEX SIGN FLAGS ALIGN BASE REL OUT_A OUT_B")
    elem, index, sign, flags, align, base, rel, out_a, out_b = sys.argv[1:]
    if (elem not in SIZES or index not in INDEX_BITS or sign not in ("nonneg", "negative")
            or flags not in ("none", "inbounds", "inbounds_nuw") or align not in ("one", "natural", "sixteen")
            or base not in ("0", "4") or rel not in ("same", "off")):
        raise SystemExit(f"gen-gep-case.py: bad row {sys.argv[1:8]}")
    base = int(base)
    want = expected(elem, sign, flags, align, base, rel)
    got = computed(elem, index, sign, flags, align, base, rel)
    if want != got:
        raise SystemExit(f"gen-gep-case.py: the row says {want} but running both sides gives {got}")
    with open(out_a, "w", encoding="utf-8") as f:
        f.write(module_a(elem, index, sign, flags, align, base))
    with open(out_b, "w", encoding="utf-8") as f:
        f.write(module_b(elem, base, rel))
    print(want)


if __name__ == "__main__":
    main()
