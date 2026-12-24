---- MODULE action_constraint_eval_error ----
\* An error a standard module's operator raises in an ACTION_CONSTRAINT TLC
\* reports plainly, not as an unexpected exception (#212).
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 0
C == x' = 1 \div 0 \/ Head(<<>>) = x
====
INIT Init
NEXT Next
ACTION_CONSTRAINT C
