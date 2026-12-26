---- MODULE constant_level_at_startup ----
\* What TLC evaluates before the search it evaluates at level 1: an
\* invariant through an operator argument is not the constant TRUE (#1169).
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Ap(O(_), a) == O(a)
T(z) == 0 = TLCGet("level") \/ x < 0
P == Ap(T, 0)
====
INIT Init
NEXT Next
INVARIANT P
CHECK_DEADLOCK FALSE
