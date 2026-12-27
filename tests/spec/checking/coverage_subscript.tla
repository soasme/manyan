---- MODULE coverage_subscript ----
\* options: -coverage 1 -workers 1
\* A variable that [A]_v or UNCHANGED v compares counts twice, as TLC
\* evaluates it in both states; the successor generator keeps it uncounted.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Keeps == UNCHANGED y
Steps == [y' = x]_x
Never == [][x' < 2]_x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ACTION_CONSTRAINT Keeps Steps
PROPERTY Never
