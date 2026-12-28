---- MODULE instance_variable_constant_level ----
\* A variable an instance replaces by a number keeps its level for SANY,
\* where the definition uses it: an error in an assumption. (#817)
EXTENDS Naturals
VARIABLE y
---- MODULE MidCase ----
EXTENDS Naturals
VARIABLE w
Sum(p, q) == w + q
====
N == INSTANCE MidCase WITH w <- 1
ASSUME N!Sum(1, 2) >= 1
Start == y = 0
Step == UNCHANGED y
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
