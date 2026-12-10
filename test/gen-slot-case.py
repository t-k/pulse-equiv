#!/usr/bin/env python3
"""Build one function pair from a row of verification/pict/slot.tsv.

    gen-slot-case.py OBJ STORE SOFF LOAD LOFF INIT LIFE REL OUT_A OUT_B

Both modules define @f(i64 %x, i8 %b) and work on one local object (OBJ: i64 = 8 bytes aligned to 8,
a16 = [16 x i8] aligned to 16, w4 = [4 x i32] aligned to 4, q4 = [4 x i64] aligned to 8, the shape
of fireemu's re2 bit sets).

A stores x at type STORE (i8, i32, i64: x truncated; v2i32: x bitcast to <2 x i32>) at offset SOFF
(zero; four; var: (b & 1) times the store size, through a getelementptr over the element type;
past: one byte too far for the store to fit), then loads LOAD (i8, i32, i64) at LOFF (same: the
store's offset; zero). Accesses promise their natural alignment, capped at the object's (the
translator refuses more). INIT zero writes zeros over the whole object first. LIFE: none (no
markers), marked (llvm.lifetime.start first, .end before the ret), store_before_start (the start
comes after the store), end_before_load (the end comes between the store and the load).

B does the same with one i8 store per byte of the value and one i8 load per byte of the result,
put together with shifts (no alignment promises). REL off makes B store byte 0 of x xor 1.

Prints the verdict the checked path must give: Equal (checked) when A is defined on every input
and B returns the same value, else NotEqual (replayed). It is worked out twice, from closed-form
rules and by simulating both functions byte by byte for both parities of b under LLVM's rules (a
store or load outside the object, or misaligned, is undefined; a store to a dead object is
undefined; bytes start poison and become poison again at each lifetime marker; a load of a poison
byte is poison); the script fails if they differ.
"""
import sys

OBJS = {"i64": ("i64", 8, 8), "a16": ("[16 x i8]", 16, 16), "w4": ("[4 x i32]", 16, 4), "q4": ("[4 x i64]", 32, 8)}
STORES = {"i8": ("i8", 1), "i32": ("i32", 4), "i64": ("i64", 8), "v2i32": ("<2 x i32>", 8)}
LOADS = {"i8": 1, "i32": 4, "i64": 8}
ELEM = {"i8": "i8", "i32": "i32", "i64": "i64", "v2i32": "i64"}


def offsets(obj, store, soff, loff, parity):
    size = OBJS[obj][1]
    s = STORES[store][1]
    so = {"zero": 0, "four": 4, "var": parity * s, "past": size - s + 1}[soff]
    lo = so if loff == "same" else 0
    return so, lo


def aligns(obj, store, load):
    oal = OBJS[obj][2]
    return min(STORES[store][1], oal), min(LOADS[load], oal)


# ---- closed-form rules ----

def rules(obj, store, soff, load, loff, init, life, rel):
    size = OBJS[obj][1]
    s = STORES[store][1]
    ls = LOADS[load]
    sa, la = aligns(obj, store, load)
    for parity in (0, 1):
        so, lo = offsets(obj, store, soff, loff, parity)
        if so + s > size or so % sa != 0:
            return "NotEqual (replayed)"          # the store is undefined
        if life in ("store_before_start", "end_before_load"):
            return "NotEqual (replayed)"          # a store to a dead object, or a load of poison
        if lo + ls > size or lo % la != 0:
            return "NotEqual (replayed)"          # the load is undefined
        if init == "none" and not (so <= lo and lo + ls <= so + s):
            return "NotEqual (replayed)"          # the load reads an unwritten byte
        if rel == "off" and lo <= so < lo + ls:
            return "NotEqual (replayed)"          # B's byte 0 differs and the load sees it
    return "Equal (checked)"


# ---- simulation ----

UB = "ub"


def simulate(side, obj, store, soff, load, loff, init, life, rel, parity):
    """The bytes the load returns, as tokens: ("x", k) is byte k of x, ("y", 0) byte 0 of x xor 1,
    0 a zero byte, None poison; or UB."""
    size = OBJS[obj][1]
    s = STORES[store][1]
    ls = LOADS[load]
    sa, la = aligns(obj, store, load)
    if side == "b":
        sa, la = 1, 1
    so, lo = offsets(obj, store, soff, loff, parity)
    alive = life == "none"
    mem = [None] * size

    def write(at, tokens, align):
        if not alive:
            return False
        if side == "a":
            if at + len(tokens) > size or at % align != 0:
                return False
            mem[at:at + len(tokens)] = tokens
            return True
        for k, t in enumerate(tokens):              # one byte at a time
            if at + k >= size:
                return False
            mem[at + k] = t
        return True

    def start():
        nonlocal alive, mem
        alive, mem = True, [None] * size

    def end():
        nonlocal alive, mem
        alive, mem = False, [None] * size

    if life in ("marked", "end_before_load"):
        start()
    if init == "zero":
        for at in range(0, size, 8):
            if not write(at, [0] * min(8, size - at), min(8, OBJS[obj][2])):
                return UB
    value = [("x", k) for k in range(s)]
    if side == "b" and rel == "off":
        value[0] = ("y", 0)
    if not write(so, value, sa):
        return UB
    if life == "store_before_start":
        start()
    if life == "end_before_load":
        end()
    if side == "a" and (lo + ls > size or lo % la != 0):
        return UB
    if side == "b" and lo + ls > size:
        return UB
    return mem[lo:lo + ls]


def simulated(*row):
    for parity in (0, 1):
        a = simulate("a", *row, parity)
        b = simulate("b", *row, parity)
        if a == UB or b == UB or None in a or None in b or a != b:
            return "NotEqual (replayed)"
    return "Equal (checked)"


# ---- the modules ----

def head():
    return ['target datalayout = "e"', "",
            "declare void @llvm.lifetime.start.p0(i64, ptr)",
            "declare void @llvm.lifetime.end.p0(i64, ptr)", ""]


def module(side, obj, store, soff, load, loff, init, life, rel):
    oty, size, oal = OBJS[obj]
    sty, s = STORES[store]
    ls = LOADS[load]
    lty = "i%d" % (8 * ls)
    sa, la = aligns(obj, store, load)
    out = head()
    out.append("define %s @f(i64 %%x, i8 %%b) {" % lty)
    out.append("  %%o = alloca %s, align %d" % (oty, oal))
    life_args = "i64 %d, ptr nonnull %%o" % size
    if life in ("marked", "end_before_load"):
        out.append("  call void @llvm.lifetime.start.p0(%s)" % life_args)
    if init == "zero":
        for at in range(0, size, 8):
            out.append("  %%z%d = getelementptr inbounds i8, ptr %%o, i64 %d" % (at, at))
            out.append("  store i64 0, ptr %%z%d, align %d" % (at, min(8, oal)))
    out.append("  %p1 = and i8 %b, 1")
    out.append("  %pz = zext i8 %p1 to i64")
    if soff == "var":
        out.append("  %%so = mul i64 %%pz, %d" % s)
    else:
        so = {"zero": 0, "four": 4, "past": size - s + 1}[soff]
        out.append("  %%so = add i64 0, %d" % so)
    if side == "a":
        if store in ("i8", "i32"):
            out.append("  %%sv = trunc i64 %%x to %s" % sty)
        elif store == "v2i32":
            out.append("  %sv = bitcast i64 %x to <2 x i32>")
        else:
            out.append("  %sv = add i64 %x, 0")
        if soff == "var":
            out.append("  %%sp = getelementptr inbounds %s, ptr %%o, i64 %%pz" % ELEM[store])
        else:
            out.append("  %sp = getelementptr inbounds i8, ptr %o, i64 %so")
        out.append("  store %s %%sv, ptr %%sp, align %d" % (sty, sa))
    else:
        for k in range(s):
            out.append("  %%sh%d = lshr i64 %%x, %d" % (k, 8 * k))
            out.append("  %%sb%d = trunc i64 %%sh%d to i8" % (k, k))
            if k == 0 and rel == "off":
                out.append("  %sc0 = xor i8 %sb0, 1")
                byte = "%sc0"
            else:
                byte = "%%sb%d" % k
            out.append("  %%sk%d = add i64 %%so, %d" % (k, k))
            out.append("  %%sp%d = getelementptr inbounds i8, ptr %%o, i64 %%sk%d" % (k, k))
            out.append("  store i8 %s, ptr %%sp%d, align 1" % (byte, k))
    if life == "store_before_start":
        out.append("  call void @llvm.lifetime.start.p0(%s)" % life_args)
    if life == "end_before_load":
        out.append("  call void @llvm.lifetime.end.p0(%s)" % life_args)
    lo = "%so" if loff == "same" else "0"
    out.append("  %%lo = add i64 %s, 0" % lo)
    if side == "a":
        out.append("  %lp = getelementptr inbounds i8, ptr %o, i64 %lo")
        out.append("  %%v = load %s, ptr %%lp, align %d" % (lty, la))
    else:
        acc = None
        for k in range(ls):
            out.append("  %%lk%d = add i64 %%lo, %d" % (k, k))
            out.append("  %%lp%d = getelementptr inbounds i8, ptr %%o, i64 %%lk%d" % (k, k))
            out.append("  %%lb%d = load i8, ptr %%lp%d, align 1" % (k, k))
            out.append("  %%lz%d = zext i8 %%lb%d to i64" % (k, k))
            out.append("  %%ls%d = shl i64 %%lz%d, %d" % (k, k, 8 * k))
            if acc is None:
                acc = "%%ls%d" % k
            else:
                out.append("  %%la%d = or i64 %s, %%ls%d" % (k, acc, k))
                acc = "%%la%d" % k
        if ls == 8:
            out.append("  %%v = add i64 %s, 0" % acc)
        else:
            out.append("  %%v = trunc i64 %s to %s" % (acc, lty))
    if life == "marked":
        out.append("  call void @llvm.lifetime.end.p0(%s)" % life_args)
    out.append("  ret %s %%v" % lty)
    out.append("}")
    return "\n".join(out) + "\n"


def main():
    if len(sys.argv) != 11:
        sys.exit(__doc__)
    row = tuple(sys.argv[1:9])
    obj, store, soff, load, loff, init, life, rel = row
    if obj not in OBJS or store not in STORES or load not in LOADS or soff not in ("zero", "four", "var", "past") \
            or loff not in ("same", "zero") or init not in ("none", "zero") \
            or life not in ("none", "marked", "store_before_start", "end_before_load") or rel not in ("same", "off"):
        sys.exit("gen-slot-case.py: bad row %r" % (row,))
    want = rules(*row)
    sim = simulated(*row)
    if want != sim:
        sys.exit("gen-slot-case.py: the rules say %s, the simulation %s for %r" % (want, sim, row))
    with open(sys.argv[9], "w") as f:
        f.write(module("a", *row))
    with open(sys.argv[10], "w") as f:
        f.write(module("b", *row))
    print(want)


main()
