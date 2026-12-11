---- MODULE RefineInner ----
EXTENDS Naturals
VARIABLES cnt, flag
Step(k) == cnt' = cnt + k /\ flag' = flag
Flip == flag' = ~flag /\ cnt' = cnt
Spec == cnt = 0 /\ flag = FALSE /\ [][Step(1) \/ Flip]_<<cnt, flag>>
====
