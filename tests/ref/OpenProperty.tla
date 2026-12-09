---- MODULE OpenProperty ----
\* P is open at x = 7 ("s" = 7 TLA+ leaves open): it is reported on its
\* own, and Inv's violation at the initial x = 8 stands. P is unknown, not
\* undefined: the behavior from x = 8 violates it whatever "s" = 7 is.
EXTENDS Naturals
VARIABLE x
Init == x \in {7, 8}
Inv == x # 8
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == <>(IF x = 7 THEN x = "s" ELSE x = 3)
====
