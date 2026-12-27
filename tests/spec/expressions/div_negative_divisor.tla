---- MODULE div_negative_divisor ----
\* (apalache-bmc-008) TLC stops at a negative divisor in \div, as at zero
\* (TLC 52a6ba2; before it floored). Integers defines \div by a CHOOSE with no value there.
EXTENDS Integers, TLC
VARIABLES a, b
Init == a \in {7, -7} /\ b \in {-2, -3}
Next == UNCHANGED <<a, b>>
Inv == PrintT(<<a, b, a \div b>>)
====
INIT Init
NEXT Next
INVARIANT Inv
