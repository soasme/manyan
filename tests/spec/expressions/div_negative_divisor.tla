---- MODULE div_negative_divisor ----
\* (apalache-bmc-008) TLC's \div rounds down for a negative divisor too:
\* not the Euclidean quotient SMT-LIB's div gives, nor a truncated one.
EXTENDS Integers, TLC
VARIABLES a, b
Init == a \in {1, 7, -1, -7, 6} /\ b \in {-2, -3}
Next == UNCHANGED <<a, b>>
ASSUME PrintT(<<1 \div (-2), 7 \div (-2), (-1) \div (-2), (-7) \div (-2), 6 \div (-3)>>)
Inv == PrintT(<<a, b, a \div b>>)
====
INIT Init
NEXT Next
INVARIANT Inv
