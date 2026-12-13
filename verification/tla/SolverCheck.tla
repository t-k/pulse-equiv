---- MODULE SolverCheck ----
EXTENDS Naturals

Phases == {"emit", "all_query", "witness_query", "done"}
EmitCodes == {"ok", "unsupported", "error"}
RcStates == {"none", "zero", "nonzero"}
AllAns == {"none", "uuu", "s1", "us2", "uus3", "bad"}
WitAns == {"none", "sat", "other"}
Verdicts == {"none", "OracleEqual", "UndefinedA", "UndefinedB", "NotEqual", "Unsupported", "Unknown", "Error"}

VARIABLES phase, emit_rc, all_rc, all_err, all_ans, failing, wit_rc, wit_err, wit_ans, verdict, exit_code
vars == <<phase, emit_rc, all_rc, all_err, all_ans, failing, wit_rc, wit_err, wit_ans, verdict, exit_code>>

Init ==
    /\ phase = "emit"
    /\ emit_rc = "ok"
    /\ all_rc = "none"
    /\ all_err = FALSE
    /\ all_ans = "none"
    /\ failing = 0
    /\ wit_rc = "none"
    /\ wit_err = FALSE
    /\ wit_ans = "none"
    /\ verdict = "none"
    /\ exit_code = 4

StepEmit(rc) ==
    /\ phase = "emit"
    /\ emit_rc' = rc
    /\ UNCHANGED <<all_rc, all_err, all_ans, failing, wit_rc, wit_err, wit_ans>>
    /\ IF rc = "ok" THEN
           /\ phase' = "all_query"
           /\ verdict' = "none"
           /\ exit_code' = 4
       ELSE IF rc = "unsupported" THEN
           /\ phase' = "done"
           /\ verdict' = "Unsupported"
           /\ exit_code' = 2
       ELSE
           /\ phase' = "done"
           /\ verdict' = "Error"
           /\ exit_code' = 4

StepAllQuery(rc, err, ans) ==
    /\ phase = "all_query"
    /\ all_rc' = rc
    /\ all_err' = err
    /\ all_ans' = ans
    /\ UNCHANGED <<emit_rc, wit_rc, wit_err, wit_ans>>
    /\ IF rc = "nonzero" \/ err \/ ans = "bad" THEN
           /\ failing' = 0
           /\ phase' = "done"
           /\ verdict' = "Unknown"
           /\ exit_code' = 3
       ELSE IF ans = "uuu" THEN
           /\ failing' = 0
           /\ phase' = "done"
           /\ verdict' = "OracleEqual"
           /\ exit_code' = 0
       ELSE
           /\ failing' = IF ans = "s1" THEN 1 ELSE IF ans = "us2" THEN 2 ELSE 3
           /\ phase' = "witness_query"
           /\ verdict' = "none"
           /\ exit_code' = 4

StepWitnessQuery(rc, err, ans) ==
    /\ phase = "witness_query"
    /\ wit_rc' = rc
    /\ wit_err' = err
    /\ wit_ans' = ans
    /\ UNCHANGED <<emit_rc, all_rc, all_err, all_ans, failing>>
    /\ phase' = "done"
    /\ IF rc = "nonzero" \/ err \/ ans # "sat" THEN
           /\ verdict' = "Unknown"
           /\ exit_code' = 3
       ELSE
           /\ verdict' = IF failing = 1 THEN "UndefinedA"
                         ELSE IF failing = 2 THEN "UndefinedB"
                         ELSE "NotEqual"
           /\ exit_code' = 1

Next ==
    \/ \E rc \in EmitCodes : StepEmit(rc)
    \/ \E rc \in {"zero", "nonzero"}, err \in BOOLEAN, ans \in {"uuu", "s1", "us2", "uus3", "bad"} :
        StepAllQuery(rc, err, ans)
    \/ \E rc \in {"zero", "nonzero"}, err \in BOOLEAN, ans \in {"sat", "other"} :
        StepWitnessQuery(rc, err, ans)
    \/ (phase = "done" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ phase \in Phases
    /\ emit_rc \in EmitCodes
    /\ all_rc \in RcStates
    /\ all_err \in BOOLEAN
    /\ all_ans \in AllAns
    /\ failing \in 0..3
    /\ wit_rc \in RcStates
    /\ wit_err \in BOOLEAN
    /\ wit_ans \in WitAns
    /\ verdict \in Verdicts
    /\ exit_code \in 0..4

DoneHasVerdict ==
    phase = "done" => verdict # "none"

ExitMatchesVerdict ==
    phase = "done" =>
        /\ (verdict = "OracleEqual" <=> exit_code = 0)
        /\ (verdict \in {"UndefinedA", "UndefinedB", "NotEqual"} <=> exit_code = 1)
        /\ (verdict = "Unsupported" <=> exit_code = 2)
        /\ (verdict = "Unknown" <=> exit_code = 3)
        /\ (verdict = "Error" <=> exit_code = 4)

SolverFailureNeverMismatch ==
    phase = "done" /\ (all_rc = "nonzero" \/ all_err \/ wit_rc = "nonzero" \/ wit_err) =>
        verdict = "Unknown" /\ exit_code = 3

OracleEqualRequiresCleanAllUnsat ==
    phase = "done" /\ verdict = "OracleEqual" =>
        emit_rc = "ok" /\ all_rc = "zero" /\ ~all_err /\ all_ans = "uuu"
====
