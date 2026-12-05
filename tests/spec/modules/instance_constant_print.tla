---- MODULE instance_constant_print ----
\* TLC evaluates the constant definitions of each instance as it starts,
\* in the order the module's context has them, and keeps their values:
\* A!D, A!E, B!D and B!E print once each then, used or not, and not where
\* they are used; L!Q!K and L!R too. A!F takes a parameter and A!G is
\* not constant: they print where used.
EXTENDS Naturals, TLC
VARIABLE l
A == INSTANCE M WITH C <- TRUE, x <- l
B == INSTANCE M WITH C <- 1 = 1, x <- l
L == INSTANCE O WITH y <- l
Init == l = 0 /\ A!D /\ B!D
Next == l < 2 /\ A!E /\ L!Q!K /\ L!R /\ A!F(l) /\ A!G /\ l' = l + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
