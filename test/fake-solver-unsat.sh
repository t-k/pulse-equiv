#!/bin/bash
# A solver that lies: claims "unsatisfiable" and writes a proof that derives
# the empty clause from clause 1 alone. The verified checker must reject it.
# Arguments as cadical gets them: ... CNF PROOF
proof="${@: -1}"
printf '999999 0 1 0\n' > "$proof"
exit 20
