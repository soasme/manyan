---- MODULE TLCOps ----
\* TLC's PrintT, Print, TLCEval and Assert, as TLC.tla defines them.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("start")
Next == /\ x < 3
        /\ Assert(x \in 0..2, "x out of range")
        /\ x' = Print("step", TLCEval(x + 1))
Small == x <= 3
====
