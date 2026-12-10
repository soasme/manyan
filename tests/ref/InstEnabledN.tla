---- MODULE InstEnabledN ----
VARIABLES x, y
E == ENABLED (x' = 0 /\ y' = 1)
EU == ENABLED (x' = 1 /\ UNCHANGED y)
EA == ENABLED <<x' = 1 /\ y' = y>>_<<x, y>>
Try(A(_)) == ENABLED A(x)
Act == x' = 1 /\ UNCHANGED y
Pass(d) == d
Sub(d) == ENABLED d
EP == ENABLED Pass(Act)
ES == Sub(Act)
Fair == WF_<<x, y>>(x' = 1 /\ y' = 2)
====
