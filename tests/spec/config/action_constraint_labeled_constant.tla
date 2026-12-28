---- MODULE action_constraint_labeled_constant ----
\* As constraint_labeled_constant (#1031).
VARIABLE x
B == l :: 3
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
ACTION_CONSTRAINT B
