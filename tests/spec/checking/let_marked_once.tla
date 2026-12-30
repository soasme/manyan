---- MODULE let_marked_once ----
\* #1697: a LET's name in an action walked, whose print a register allows
\* once: evaluated again at each read, as TLC does, or kept, one line prints.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Mark(v) == IF TLCGet(1) = 1 \/ (PrintT("marked") /\ TLCSet(1, 1)) THEN v ELSE v
Next == LET r == Mark(x + 1) IN r <= 3 /\ r > 0 /\ x' = r
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
