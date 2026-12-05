---- MODULE dfid_constraint ----
\* -dfid leaves a state outside the model unexpanded and uncounted, and
\* the state it is reached from is not deadlocked.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
C == x < 3
====
INIT Init
NEXT Next
CONSTRAINT C
