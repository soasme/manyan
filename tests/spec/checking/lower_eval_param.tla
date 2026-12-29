---- MODULE lower_eval_param ----
\* Move's b is a place, the words of side: what -comp computes in the
\* engine of it, as there's union, takes b's value, not its words.
\* lowered: none given up
EXTENDS Naturals, FiniteSets
VARIABLES side, bank
Other(b) == IF b = "E" THEN "W" ELSE "E"
Move(S, b) == LET there == bank[Other(b)] \cup S
              IN  /\ Cardinality(there) <= 2
                  /\ side' = Other(b)
                  /\ bank' = [i \in {"E", "W"} |-> IF i = b THEN bank[b] \ S ELSE there]
Init == side = "E" /\ bank = [i \in {"E", "W"} |-> IF i = "E" THEN {1, 2, 3} ELSE {}]
Next == \E S \in SUBSET bank[side] : S # {} /\ Move(S, side)
TypeOK == side \in {"E", "W"} /\ bank \in [{"E", "W"} -> SUBSET {1, 2, 3}]
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
