---- MODULE dfid_depth ----
\* -dfid N goes no deeper than N: with states left beyond it TLC reports
\* neither an error nor that it has checked them all.
\* options: -dfid 3 -deadlock -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
INIT Init
NEXT Next
