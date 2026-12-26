---- MODULE community_dyadic_overflow ----
\* Reduce of a num of -2^31 and a den of 0 has 2^31 for its greatest common
\* divisor, which TLC's Java refuses. (soasme/manyan#853)
EXTENDS DyadicRationals, Integers
VARIABLE a
Init == a = 0
Next == a' = a
Safe == Half([num |-> -2147483647 - 1, den |-> a]).den = 0
====
INIT Init
NEXT Next
INVARIANT Safe
CHECK_DEADLOCK FALSE
