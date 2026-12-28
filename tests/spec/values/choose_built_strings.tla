---- MODULE choose_built_strings ----
\* CHOOSE over strings built at run time takes the first in TLC's order, which
\* is the order the strings were first seen in.
EXTENDS Naturals, TLC
VARIABLE tag
Mentioned == <<"9", "8">>
Init == tag = CHOOSE s \in {ToString(8), ToString(9)} : TRUE
Next == UNCHANGED tag
ASSUME PrintT(CHOOSE s \in {ToString(31), ToString(30)} : TRUE)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
