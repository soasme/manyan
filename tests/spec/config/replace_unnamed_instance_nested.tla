\* Through unnamed INSTANCEs alone, nested, a definition is the root module's:
\* D <- E replaces it, as TLC (#224).
---- MODULE replace_unnamed_instance_nested ----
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
