#!/bin/bash
# tools/solver-portfolio.pl: the first configuration runs alone; the second starts after the delay
# (or at once when the first fails), and the first answer (10 or 20) wins. Its proof and output
# are the ones the checker sees, and the configuration still running is stopped. The solvers here
# are scripts that write which configuration they are into the proof and the output.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
P="$ROOT/tools/solver-portfolio.pl"
work="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-portfolio.XXXXXX")"
trap 'rm -rf "$work"' EXIT
fail=0
# fake.sh NAME SECONDS STATUS ARGS... CNF PROOF: sleeps, then answers with STATUS.
cat > "$work/fake.sh" <<'EOF'
#!/bin/bash
name="$1"; secs="$2"; st="$3"; shift 3
proof="${@: -1}"
echo "$name started" >> "$(dirname "$proof")/started"
sleep "$secs"
echo "v $name 0"
echo "$name proof" > "$proof"
exit "$st"
EOF
chmod +x "$work/fake.sh"
F="$work/fake.sh"
case_() { # NAME WANT_STATUS WANT_WINNER WANT_STARTED DELAY FIRST [THEN]
  local name="$1" want_st="$2" want_win="$3" want_started="$4" delay="$5"
  shift 5
  local d="$work/$name"
  mkdir "$d"
  : > "$d/problem.cnf"
  local st=0 out
  out="$("$P" "$delay" "$@" -- -q --lrat "$d/problem.cnf" "$d/proof.lrat" 2>&1)" || st=$?
  local started
  started="$(sort "$d/started" 2> /dev/null | tr '\n' ' ')"
  if [ "$st" != "$want_st" ]; then
    echo "FAIL $name: status $st, wanted $want_st ($out)"; fail=$((fail + 1)); return
  fi
  if [ -n "$want_win" ] && { [ "$out" != "v $want_win 0" ] || [ "$(cat "$d/proof.lrat" 2> /dev/null)" != "$want_win proof" ]; }; then
    echo "FAIL $name: output '$out', proof '$(cat "$d/proof.lrat" 2> /dev/null)', wanted $want_win"; fail=$((fail + 1)); return
  fi
  if [ "$started" != "$want_started" ]; then
    echo "FAIL $name: started '$started', wanted '$want_started'"; fail=$((fail + 1)); return
  fi
  if [ -n "$(find "$d" -name 'proof.lrat.*' -print)" ]; then
    echo "FAIL $name: left $(find "$d" -name 'proof.lrat.*' -print | tr '\n' ' ')"; fail=$((fail + 1)); return
  fi
  echo "PASS $name"
}
# The first answers before the delay: the second never starts.
case_ first-fast 20 a "a started " 5 "$F a 0 20" "$F b 0 20"
# The first is slow: the second starts after the delay and wins; the first is stopped.
case_ second-wins 20 b "a started b started " 1 "$F a 30 20" "$F b 0 20"
# A satisfiable answer wins the same way, with its model.
case_ second-sat 10 b "a started b started " 1 "$F a 30 20" "$F b 0 10"
# The first fails at once: the second starts without waiting for the delay.
case_ first-fails 20 b "a started b started " 30 "$F a 0 1" "$F b 0 20"
# Both fail: the first fails at once, the second starts immediately and also fails;
# the status is that of the last one to fail, which the checker reports as a failed solver.
case_ both-fail 3 "" "a started b started " 30 "$F a 0 2" "$F b 0 3"
# One configuration only.
case_ single 20 a "a started " 0 "$F a 0 20"
# The first answers after the second has started: the first still wins.
case_ first-late 20 a "a started b started " 1 "$F a 2 20" "$F b 30 20"
# Bad arguments.
if "$P" x "$F a 0 20" -- "$work/x.cnf" "$work/x.lrat" > /dev/null 2>&1; then
  echo "FAIL a delay that is not a number is accepted"; fail=$((fail + 1))
fi
if "$P" 1 "$F a 0 20" "$work/x.cnf" "$work/x.lrat" > /dev/null 2>&1; then
  echo "FAIL a call without -- is accepted"; fail=$((fail + 1))
fi
# Stopped from outside (as tools/run-limited.pl stops the checker): no solver outlives it.
d="$work/stopped"
mkdir "$d"
: > "$d/problem.cnf"
perl "$ROOT/tools/run-limited.pl" 2 "$P" 0 "$F a 60 20" "$F b 60 20" -- "$d/problem.cnf" "$d/proof.lrat" > /dev/null 2>&1
st=$?
sleep 1
left="$(pgrep -f "$d/proof.lrat" || true)"
if [ "$st" != 142 ] || [ -n "$left" ]; then
  echo "FAIL stopped: status $st, left: $left"; fail=$((fail + 1))
  for pid in $left; do kill "$pid" 2> /dev/null || true; done
else
  echo "PASS stopped"
fi
[ "$fail" = 0 ]
