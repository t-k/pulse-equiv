#!/usr/bin/env python3
"""Build one function pair from a row of verification/pict/crc.tsv.

    gen-crc-case.py FAMILY BITS ACC DATA REL OUT_A OUT_B

Each module has @f(ptr), reading a 16-byte buffer: the accumulator at 0 and the data at 8.
A calls the instruction; B feeds the same bits one at a time in plain IR:
c = (c >> 1) ^ (poly & -((c ^ d_i) & 1)) for i = 0 .. BITS - 1, with the same polynomial
(REL same) or the other one (REL poly). Prints the expected verdict of the checked path:
"Equal (checked)" for same, "NotEqual (replayed)" for poly (the constants are chosen so that the
two polynomials give different results; this is checked here).
"""
import sys

IEEE = 0xEDB88320
CASTAGNOLI = 0x82F63B78
ACC_CONST = 0x9E3779B9
DATA_CONST = 0x0123456789ABCDEF


def crc(poly, c, d, n):
    for i in range(n):
        if (c ^ (d >> i)) & 1:
            c = (c >> 1) ^ poly
        else:
            c >>= 1
    return c


def main():
    family, bits, acc, data, rel, out_a, out_b = sys.argv[1:]
    bits = int(bits)
    if family not in ("arm_ieee", "arm_c", "x86") or bits not in (8, 16, 32, 64):
        raise SystemExit("gen-crc-case.py: unknown family or width")
    if acc not in ("input", "const") or data not in ("input", "wide", "const") or rel not in ("same", "poly"):
        raise SystemExit("gen-crc-case.py: unknown operand shape or relation")
    if data == "wide" and (family == "x86" or bits >= 32):
        raise SystemExit("gen-crc-case.py: wide data is the ARM byte and halfword forms only")
    poly = IEEE if family == "arm_ieee" else CASTAGNOLI
    other = CASTAGNOLI if poly == IEEE else IEEE

    # The instruction's types: x86 64 has an i64 accumulator and result; ARM takes i32 data for
    # 8, 16 and 32 bits and i64 for 64; x86 takes the data at its own width.
    acc_ty = "i64" if family == "x86" and bits == 64 else "i32"
    if family == "x86":
        data_ty = "i%d" % bits
        name = "llvm.x86.sse42.crc32.%s.%d" % ("64" if bits == 64 else "32", bits)
    else:
        data_ty = "i64" if bits == 64 else "i32"
        suffix = {8: "b", 16: "h", 32: "w", 64: "x"}[bits]
        name = "llvm.aarch64.crc32%s%s" % ("c" if family == "arm_c" else "", suffix)

    head = ['target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"', "",
            "define %s @f(ptr %%0) {" % acc_ty]
    loads = []
    if acc == "input":
        loads.append("  %%acc = load %s, ptr %%0, align 1" % acc_ty)
        acc_v = "%acc"
    else:
        acc_v = str(ACC_CONST)
    loads.append("  %dp = getelementptr inbounds i8, ptr %0, i64 8")
    if data == "const":
        d_v = str(DATA_CONST & ((1 << int(data_ty[1:])) - 1))
    elif data == "wide":
        loads.append("  %%d = load %s, ptr %%dp, align 1" % data_ty)
        d_v = "%d"
    else:
        loads.append("  %%dn = load i%d, ptr %%dp, align 1" % bits)
        if data_ty == "i%d" % bits:
            d_v = "%dn"
        else:
            loads.append("  %%d = zext i%d %%dn to %s" % (bits, data_ty))
            d_v = "%d"

    a = head + loads + [
        "  %%r = call %s @%s(%s %s, %s %s)" % (acc_ty, name, acc_ty, acc_v, data_ty, d_v),
        "  ret %s %%r" % acc_ty, "}", "",
        "declare %s @%s(%s, %s)" % (acc_ty, name, acc_ty, data_ty)]

    b = head + loads
    # The state is the low 32 bits of the accumulator; the data enters bit by bit.
    if acc_ty == "i64":
        b.append("  %%c0 = trunc i64 %s to i32" % acc_v)
    else:
        b.append("  %%c0 = add i32 %s, 0" % acc_v)
    width = int(data_ty[1:])
    cast = "trunc" if width > 32 else "zext" if width < 32 else "bitcast"
    for i in range(bits):
        b += ["  %%s%d = lshr %s %s, %d" % (i, data_ty, d_v, i),
              "  %%t%d = %s %s %%s%d to i32" % (i, cast, data_ty, i),
              "  %%x%d = xor i32 %%c%d, %%t%d" % (i, i, i),
              "  %%b%d = and i32 %%x%d, 1" % (i, i),
              "  %%m%d = sub i32 0, %%b%d" % (i, i),
              "  %%p%d = and i32 %%m%d, %d" % (i, i, poly if rel == "same" else other),
              "  %%h%d = lshr i32 %%c%d, 1" % (i, i),
              "  %%c%d = xor i32 %%h%d, %%p%d" % (i + 1, i, i)]
    if acc_ty == "i64":
        b += ["  %%r = zext i32 %%c%d to i64" % bits, "  ret i64 %r"]
    else:
        b.append("  ret i32 %%c%d" % bits)
    b.append("}")

    if rel == "poly" and acc == "const" and data == "const":
        d = DATA_CONST & ((1 << bits) - 1)
        if crc(poly, ACC_CONST, d, bits) == crc(other, ACC_CONST, d, bits):
            raise SystemExit("gen-crc-case.py: the constants do not tell the polynomials apart")
    with open(out_a, "w") as handle:
        handle.write("\n".join(a) + "\n")
    with open(out_b, "w") as handle:
        handle.write("\n".join(b) + "\n")
    print("Equal (checked)" if rel == "same" else "NotEqual (replayed)")


if __name__ == "__main__":
    main()
