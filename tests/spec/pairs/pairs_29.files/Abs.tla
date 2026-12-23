---- MODULE Abs ----
EXTENDS Integers
VARIABLE a
ASpec == a = 0 /\ [][a' = a + 1 \/ a' = 0]_a
BadSpec == a = 0 /\ [][a' = a + 1]_a
====
