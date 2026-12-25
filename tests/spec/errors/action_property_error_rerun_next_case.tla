---- MODULE action_property_error_rerun_next_case ----
\* As TLC reruns the step Next fails with a runtime error, not a standard module's.
\* options: -continue
EXTENDS Naturals, Sequences, TLC
VARIABLE n
Begin == n = 0
Move == n < 3 /\ (n' = n + 2 \/ n' = CASE n = 9 -> 1)
Rule == [][Head(<<>>) = n']_n
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
PROPERTY Rule
