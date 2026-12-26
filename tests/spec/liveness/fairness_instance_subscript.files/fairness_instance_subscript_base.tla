---- MODULE fairness_instance_subscript_base ----
EXTENDS Naturals
CONSTANT N
VARIABLE q
A == q < N /\ q' = q + 1
w == <<q>>
W(n) == <<q, n>>
M == INSTANCE fairness_instance_subscript_u WITH r <- q
====
