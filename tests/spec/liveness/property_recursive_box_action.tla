---- MODULE property_recursive_box_action ----
\* semantics: a property defined through a RECURSIVE operator whose IF
\* guards are constant: x1(FALSE) is x1(TRUE), which is [][x']_x0, an
\* action property violated on the first step (as Apalache finds). TLC
\* rejects it as it does the IF (tlaplus/tlaplus#1389; the Validation Test
\* Suite's Def1Recursive with Boxed; issue 122).
\* options: -deadlock
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
RECURSIVE x1(_)
x1(d) == IF d THEN [][x']_x0 ELSE x1(~d)
Prop == x1(FALSE)
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
