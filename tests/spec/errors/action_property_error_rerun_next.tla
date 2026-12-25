---- MODULE action_property_error_rerun_next ----
\* An action property fails to evaluate, then Next fails as TLC reruns the step: Next's error ends the run.
EXTENDS Naturals, Sequences, TLC
VARIABLE n
Begin == n = 0
Move == n < 3 /\ (n' = n + 2 \/ n' = 2000000000 + 2000000000)
Rule == [][Head(<<>>) = n']_n
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
PROPERTY Rule
