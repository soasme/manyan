---- MODULE replace_operator_constant_wrong_arity ----
EXTENDS Naturals, TLC
CONSTANT Add(_, _)
Three == 3
VARIABLE n
Begin == n = 0
Move == n < Add(1, 1) /\ n' = n + 1
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
CONSTANT Add <- Three
