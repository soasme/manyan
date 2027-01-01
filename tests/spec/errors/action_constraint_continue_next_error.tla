---- MODULE action_constraint_continue_next_error ----
\* Going on past an ACTION_CONSTRAINT error on a successor, when the action that
\* made it fails later: TLC replays the step, and reports that action's error, not
\* the constraint's again.
EXTENDS Naturals, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == y' = 0 /\ (x' = 1 \/ ((<<1, 2>> \in STRING) /\ UNCHANGED x))
Con == Cardinality(Nat) = 0 \/ x' >= x
====
INIT Init
NEXT Next
ACTION_CONSTRAINT Con
\* options: -continue
