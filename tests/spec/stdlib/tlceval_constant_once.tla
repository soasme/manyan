---- MODULE tlceval_constant_once ----
\* TLCEval of an expression of constant level is computed once and kept,
\* TLCGet("level") too.
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Own(n) == TLCEval(TLCGet("level"))
Inv == PrintT(<<x, TLCEval(TLCGet("level")), Own(1)>>)
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
