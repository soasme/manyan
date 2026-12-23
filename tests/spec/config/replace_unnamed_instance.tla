\* D <- E replaces a definition an unnamed INSTANCE brings, a name of the
\* root module, as TLC (#224); only I!D of a named instance stays D.
---- MODULE replace_unnamed_instance ----
EXTENDS Integers
INSTANCE H
VARIABLE x
Bad(n) == n = 0
Init == x = 0
Next == x < 3 /\ Ok(x) /\ x' = x + 1
====
INIT Init
NEXT Next
CONSTANT Ok <- Bad
CHECK_DEADLOCK FALSE
