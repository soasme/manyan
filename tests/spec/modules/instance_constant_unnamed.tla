---- MODULE instance_constant_unnamed ----
\* As TLC, the constant definitions an unnamed or LOCAL instance brings
\* are evaluated once as TLC starts, as are a parameter-free module's for
\* each instance of it; P's PI!K by P, not again by the module extending it.
EXTENDS Naturals, TLC, P
VARIABLE l
CONSTANT X
INSTANCE M WITH C <- X, x <- l
L == INSTANCE N
LOCAL Z == INSTANCE N
Init == l = 0 /\ D /\ L!K /\ PI!K
Next == l < 2 /\ D /\ Z!K /\ L!f[1] /\ l' = l + 1
====
INIT Init
NEXT Next
CONSTANT X = TRUE
CHECK_DEADLOCK FALSE
