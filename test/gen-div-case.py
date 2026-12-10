#!/usr/bin/env python3
"""Build one function pair from a row of verification/pict/div.tsv.

    gen-div-case.py OP W DIVISOR DIVIDEND EXACT REL OUT_A OUT_B

Each module has @f(ptr) returning iW, reading a 16-byte buffer: the dividend x at 0 and the
divisor input b at 8. A is one division, r = OP [exact] iW x', d, where x' is x (DIVIDEND input),
x with the sign bit cleared (nonneg) or x with the low 3 bits cleared (aligned), and d is
  pow2    the constant 2^3,
  minus1  the constant -1,
  var_nz  b | 1, and for sdiv/srem (b | 1) & smax (never 0, never -1),
  var     b.
B (REL same) computes the same thing: a shift or mask for pow2, a compare, select or negation for
minus1, and for the variable divisors the same operation on a divisor of the same value computed
another way ((b & -2) | 1, or b ^ 5 ^ 5). (Extending the operands to 2W bits instead is not
answered within 300 s at 64 bits: a 128-bit divider against a 64-bit one.) REL off changes one
constant of B (the shift amount, the value compared against, the divisor mask) so that the two
differ somewhere A is defined.

Prints the verdict the checked path must give. It is worked out from the row and also computed by
running both sides on every input at 8 bits with the same factors; the script fails if they differ.
A pair is equal only if A is defined and returns a value other than poison on every input (as for
every pair of the checked path), so an exact division that can leave a remainder is never equal.
"""
import sys

K = 3


def expected(op, divisor, dividend, exact, rel):
    signed = op in ("sdiv", "srem")
    if rel == "off" or divisor == "var":
        return "NotEqual (replayed)"       # B differs, or A is undefined at b = 0
    if divisor == "minus1":
        if signed and dividend != "nonneg":
            return "NotEqual (replayed)"   # undefined at the smallest value (a multiple of 8)
        if op == "udiv" and exact == "yes":
            return "NotEqual (replayed)"   # poison unless x is 0 or the largest value
        return "Equal (checked)"           # sdiv exact by -1 never leaves a remainder
    if exact == "yes" and not (divisor == "pow2" and dividend == "aligned"):
        return "NotEqual (replayed)"       # a remainder is possible, and A is poison there
    return "Equal (checked)"


# ---- the semantics of both sides at a small width, for the cross-check ----

UB, POISON = "ub", "poison"


def signed_of(w, v):
    return v - (1 << w) if v >> (w - 1) else v


def div_op(op, exact, w, x, y):
    """LLVM udiv/sdiv/urem/srem on w-bit patterns: UB, POISON or the result pattern."""
    mask = (1 << w) - 1
    signed = op in ("sdiv", "srem")
    if y == 0:
        return UB
    if signed and y == mask and x == 1 << (w - 1):
        return UB
    a, b = (signed_of(w, x), signed_of(w, y)) if signed else (x, y)
    q = abs(a) // abs(b)
    if (a < 0) != (b < 0):
        q = -q
    r = a - b * q
    if op.endswith("rem"):
        return r & mask
    if exact == "yes" and r != 0:
        return POISON
    return q & mask


def operands(w, divisor, dividend, signed, x, b, off=False):
    mask = (1 << w) - 1
    smax = mask >> 1
    xv = x & smax if dividend == "nonneg" else x & (mask ^ 7) if dividend == "aligned" else x
    if divisor == "pow2":
        d = 1 << K
    elif divisor == "minus1":
        d = mask
    elif divisor == "var_nz":
        d = b | (3 if off else 1)
        if signed:
            d &= smax
    else:
        d = b
    return xv, d


def side_a(op, w, divisor, dividend, exact, x, b):
    xv, d = operands(w, divisor, dividend, op in ("sdiv", "srem"), x, b)
    return div_op(op, exact, w, xv, d)


def side_b(op, w, divisor, dividend, exact, rel, x, b):
    mask = (1 << w) - 1
    signed = op in ("sdiv", "srem")
    off = rel == "off"
    xv, _ = operands(w, divisor, dividend, signed, x, b)
    if divisor == "pow2":
        k = K + 1 if off else K
        sx = signed_of(w, xv)
        if op == "udiv":
            if exact == "yes" and xv & ((1 << k) - 1):
                return POISON
            return xv >> k
        if op == "urem":
            return xv & ((1 << k) - 1)
        if op == "sdiv":
            if exact == "yes":
                if xv & ((1 << k) - 1):
                    return POISON
                return (sx >> k) & mask
            t = (sx + ((xv >> (w - 1)) and (1 << k) - 1))
            return (t >> k) & mask
        t = (xv + ((mask >> (w - k)) if xv >> (w - 1) else 0)) & mask
        return (xv - (t & (mask ^ ((1 << k) - 1)))) & mask
    if divisor == "minus1":
        if op == "udiv":
            return int(xv == (0 if off else mask))
        if op == "urem":
            return (1 if xv == 0 else xv) if off else (0 if xv == mask else xv)
        if op == "sdiv":
            return ((1 if off else 0) - xv) & mask
        return xv & 1 if off else 0
    # the variable divisors: the same operation on a divisor of the same value
    _, d = operands(w, divisor, dividend, signed, x, b, off)
    return div_op(op, exact, w, xv, d)


def brute(op, divisor, dividend, exact, rel):
    w = 8
    for x in range(256):
        for b in range(256):
            a = side_a(op, w, divisor, dividend, exact, x, b)
            if a in (UB, POISON):
                return "NotEqual (replayed)"
            bb = side_b(op, w, divisor, dividend, exact, rel, x, b)
            if a != bb:
                return "NotEqual (replayed)"
    return "Equal (checked)"


# ---- the IR ----

def dividend_ir(w, dividend):
    """The lines that load x and the name of x'."""
    lines = ["  %%x0 = load i%d, ptr %%0, align 1" % w]
    if dividend == "nonneg":
        lines.append("  %%x = and i%d %%x0, %d" % (w, (1 << (w - 1)) - 1))
        return lines, "%x"
    if dividend == "aligned":
        lines.append("  %%x = and i%d %%x0, -8" % w)
        return lines, "%x"
    return lines, "%x0"


def divisor_ir(w, divisor, signed, off, other_way=False):
    """The lines that compute d and its operand text (a literal for the constant divisors).
    other_way computes the same value with other instructions."""
    if divisor == "pow2":
        return [], str(1 << K)
    if divisor == "minus1":
        return [], "-1"
    lines = ["  %p = getelementptr i8, ptr %0, i64 8", "  %%b = load i%d, ptr %%p, align 1" % w]
    if divisor == "var":
        if not other_way:
            return lines, "%b"
        lines.append("  %%b1 = xor i%d %%b, 5" % w)
        lines.append("  %%b2 = xor i%d %%b1, 5" % w)
        return lines, "%b2"
    if other_way:
        lines.append("  %%b1 = and i%d %%b, -2" % w)
        lines.append("  %%d1 = or i%d %%b1, %d" % (w, 3 if off else 1))
    else:
        lines.append("  %%d1 = or i%d %%b, %d" % (w, 3 if off else 1))
    if not signed:
        return lines, "%d1"
    lines.append("  %%d = and i%d %%d1, %d" % (w, (1 << (w - 1)) - 1))
    return lines, "%d"


def ir_a(op, w, divisor, dividend, exact):
    lines, x = dividend_ir(w, dividend)
    more, d = divisor_ir(w, divisor, op in ("sdiv", "srem"), False)
    lines += more
    lines.append("  %%r = %s%s i%d %s, %s" % (op, " exact" if exact == "yes" else "", w, x, d))
    return lines


def ir_b(op, w, divisor, dividend, exact, rel):
    signed = op in ("sdiv", "srem")
    off = rel == "off"
    lines, x = dividend_ir(w, dividend)
    if divisor == "pow2":
        k = K + 1 if off else K
        ex = " exact" if exact == "yes" else ""
        if op == "udiv":
            lines.append("  %%r = lshr%s i%d %s, %d" % (ex, w, x, k))
        elif op == "urem":
            lines.append("  %%r = and i%d %s, %d" % (w, x, (1 << k) - 1))
        elif op == "sdiv" and exact == "yes":
            lines.append("  %%r = ashr exact i%d %s, %d" % (w, x, k))
        else:
            lines.append("  %%s = ashr i%d %s, %d" % (w, x, w - 1))
            lines.append("  %%bias = lshr i%d %%s, %d" % (w, w - k))
            lines.append("  %%t = add i%d %s, %%bias" % (w, x))
            if op == "sdiv":
                lines.append("  %%r = ashr i%d %%t, %d" % (w, k))
            else:
                lines.append("  %%m = and i%d %%t, %d" % (w, -(1 << k)))
                lines.append("  %%r = sub i%d %s, %%m" % (w, x))
    elif divisor == "minus1":
        if op == "udiv":
            lines.append("  %%c = icmp eq i%d %s, %d" % (w, x, 0 if off else -1))
            lines.append("  %%r = zext i1 %%c to i%d" % w)
        elif op == "urem":
            lines.append("  %%c = icmp eq i%d %s, %d" % (w, x, 0 if off else -1))
            lines.append("  %%r = select i1 %%c, i%d %d, i%d %s" % (w, 1 if off else 0, w, x))
        elif op == "sdiv":
            lines.append("  %%r = sub i%d %d, %s" % (w, 1 if off else 0, x))
        else:
            lines.append("  %%r = and i%d %s, %d" % (w, x, 1 if off else 0))
    else:
        more, d = divisor_ir(w, divisor, signed, off, other_way=True)
        lines += more
        lines.append("  %%r = %s%s i%d %s, %s" % (op, " exact" if exact == "yes" else "", w, x, d))
    return lines


def module(w, body):
    return ('target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
            "define i%d @f(ptr %%0) {\n%s\n  ret i%d %%r\n}\n" % (w, "\n".join(body), w))


def main():
    if len(sys.argv) != 9:
        raise SystemExit(__doc__)
    op, w, divisor, dividend, exact, rel, out_a, out_b = sys.argv[1:]
    w = int(w)
    if op not in ("udiv", "sdiv", "urem", "srem") or w not in (8, 16, 32, 64) or \
            divisor not in ("pow2", "minus1", "var_nz", "var") or dividend not in ("input", "nonneg", "aligned") or \
            exact not in ("no", "yes") or rel not in ("same", "off"):
        raise SystemExit("gen-div-case.py: bad row: %s" % " ".join(sys.argv[1:7]))
    if exact == "yes" and op.endswith("rem"):
        raise SystemExit("gen-div-case.py: exact applies to udiv and sdiv only")
    want = expected(op, divisor, dividend, exact, rel)
    seen = brute(op, divisor, dividend, exact, rel)
    if want != seen:
        raise SystemExit("gen-div-case.py: the row says %s, running both sides at 8 bits gives %s" % (want, seen))
    with open(out_a, "w") as handle:
        handle.write(module(w, ir_a(op, w, divisor, dividend, exact)))
    with open(out_b, "w") as handle:
        handle.write(module(w, ir_b(op, w, divisor, dividend, exact, rel)))
    print(want)


if __name__ == "__main__":
    main()
