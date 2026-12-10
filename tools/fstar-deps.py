#!/usr/bin/env python3
"""Make rules for the F* modules in proof/fstar: one .checked file per module,
depending on its source and on the .checked files of the PEquiv modules it
names. A name counts when it is the longest PEquiv.* prefix that is a module,
so qualified uses without an `open` are covered too."""
import os
import re
import sys

proof = sys.argv[1] if len(sys.argv) > 1 else "proof/fstar"
cache = sys.argv[2] if len(sys.argv) > 2 else "build/fstar-cache"
modules = sorted(f[:-4] for f in os.listdir(proof) if f.startswith("PEquiv.") and f.endswith(".fst"))
known = set(modules)
for m in modules:
    text = open(os.path.join(proof, m + ".fst")).read()
    text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
    deps = set()
    for name in re.findall(r"PEquiv(?:\.[A-Z][A-Za-z0-9_]*)+", text):
        parts = name.split(".")
        for n in range(len(parts), 1, -1):
            if ".".join(parts[:n]) in known:
                deps.add(".".join(parts[:n]))
                break
    deps.discard(m)
    targets = " ".join(f"{cache}/{d}.fst.checked" for d in sorted(deps))
    print(f"{cache}/{m}.fst.checked: {proof}/{m}.fst {targets}".rstrip())
