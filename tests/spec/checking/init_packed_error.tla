---- MODULE init_packed_error ----
\* A filter that fails at one candidate: the engine's error, after the states before it.
EXTENDS Naturals
VARIABLES x, f
Init == /\ x \in 0 .. 5
        /\ f \in [1 .. 2 -> 0 .. 3]
        /\ 6 \div (5 - x) # 3
Next == x' = x /\ f' = f
====

INIT Init
NEXT Next
