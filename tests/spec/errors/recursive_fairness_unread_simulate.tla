\* options: -simulate num=5 -depth 10
---- MODULE recursive_fairness_unread_simulate ----
EXTENDS Naturals
VARIABLE x
B == x' = 1 - x
RECURSIVE F(_)
F(n) == F(n + 1) /\ WF_x(B)
Spec == x = 0 /\ [][B]_x /\ F(0)
====
SPECIFICATION Spec
