---- MODULE replace_through_unnamed_instance_positions ----
\* A configuration replacement through an unnamed INSTANCE lists the call once in the nested positions.
EXTENDS Integers
VARIABLE x
INSTANCE Below
Bad(n) == n < 3
Init == x = 0
Next == Ok(x) /\ x' = x + "a"
====
INIT Init
NEXT Next
CONSTANT Ok <- [Below] Bad
