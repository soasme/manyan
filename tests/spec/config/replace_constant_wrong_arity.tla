---- MODULE replace_constant_wrong_arity ----
EXTENDS Naturals, TLC
CONSTANT Cap
Plus(a, b) == a + b
VARIABLE n
Begin == n = 0
Move == n < Cap /\ n' = n + 1
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
CONSTANT Cap <- Plus
