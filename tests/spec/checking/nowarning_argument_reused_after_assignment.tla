\* The value of an argument holds for the states that have what was assigned
\* when it was evaluated, or more: after a variable it was evaluated with is
\* assigned another value, the argument is its disjunction again.
---- MODULE nowarning_argument_reused_after_assignment ----
\* options: -nowarning
EXTENDS Naturals
VARIABLES x, y
Begin == x = 0 /\ y = 0
Twice(g) == g /\ g /\ x' = x /\ y' = y
Pass(f) == Twice(f) /\ f = TRUE /\ Twice(f)
Reuse(f) == x' \in {0, 1} /\ f = TRUE /\ y' = 0 /\ f
Move == Pass(x = 0 \/ x < 3) \/ Reuse(x = 0 \/ x < 3)
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
