---- MODULE div_negative_dividend ----
\* TLC 52a6ba2 floors a negative dividend: -1 \div 2 is -1, not 0.
EXTENDS Integers, TLC
VARIABLES a, b
Init == a \in {-7, -4, -1, 0, 1, 7} /\ b \in {1, 2, 3}
Next == UNCHANGED <<a, b>>
Inv == PrintT(<<a, b, a \div b>>)
====
INIT Init
NEXT Next
INVARIANT Inv
