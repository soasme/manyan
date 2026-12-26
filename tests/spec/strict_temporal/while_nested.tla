\* options: -strict
\* semantics: -+-> under a temporal operator keeps TLC's error, with a line on it.
---- MODULE while_nested ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == []((x = 0 /\ x = 1) -+-> (x = 0))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
