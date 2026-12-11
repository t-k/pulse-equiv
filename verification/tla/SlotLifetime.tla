---- MODULE SlotLifetime ----
EXTENDS Naturals, Sequences

Poison == "poison"
Values == {Poison, "zero", "one"}
Size == 2
Bytes == 1..Size
PoisonOffset == Size + 1
Offsets == 0..PoisonOffset
Widths == 1..Size
Alignments == {1, 2}
Empty == [i \in Bytes |-> Poison]

VARIABLES alive, bytes, defined, outcome
vars == <<alive, bytes, defined, outcome>>

Init ==
    /\ alive \in BOOLEAN
    /\ bytes = Empty
    /\ defined = {}
    /\ outcome = "ok"

Lifetime(start) ==
    /\ alive' = start
    /\ bytes' = Empty
    /\ defined' = {}
    /\ outcome' = "ok"

Valid(off, width, align) ==
    IF off = PoisonOffset THEN FALSE
    ELSE off % align = 0 /\ off + width <= Size

Load(off, width, align) ==
    /\ UNCHANGED <<alive, bytes, defined>>
    /\ outcome' =
        IF Valid(off, width, align)
        THEN IF \E i \in (off + 1)..(off + width) : bytes[i] = Poison
             THEN Poison ELSE "value"
        ELSE "ub"

Store(off, data, align) ==
    /\ UNCHANGED alive
    /\ IF alive /\ Valid(off, Len(data), align)
        THEN LET touched == (off + 1)..(off + Len(data))
             IN /\ bytes' = [i \in Bytes |-> IF i \in touched THEN data[i - off] ELSE bytes[i]]
                /\ defined' = (defined \ touched) \cup {i \in touched : data[i - off] # Poison}
                /\ outcome' = "ok"
        ELSE /\ UNCHANGED <<bytes, defined>>
             /\ outcome' = "ub"

Next ==
    \/ \E start \in BOOLEAN : Lifetime(start)
    \/ \E off \in Offsets, width \in Widths, align \in Alignments :
        \/ Load(off, width, align)
        \/ \E data \in [1..width -> Values] : Store(off, data, align)

Spec == Init /\ [][Next]_vars

ValidCell ==
    /\ bytes \in [Bytes -> Values]
    /\ defined = {i \in Bytes : bytes[i] # Poison}
    /\ ~alive => defined = {}

FailedAccessPreservesCell == [][outcome' = "ub" => UNCHANGED <<alive, bytes>>]_vars
====
