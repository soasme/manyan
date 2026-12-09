---- MODULE property_if_box_action ----
\* semantics: IF c THEN F ELSE G with c constant is F or G, so the
\* property is [][x']_x0, an action property violated on the first step
\* (as Apalache finds). TLC takes the IF to its tableau, which cannot take
\* [][A]_v, and rejects it: "Temporal formulas containing actions must be
\* of forms <>[]A or []<>A." (tlaplus/tlaplus#1389, issue 122).
\* options: -deadlock
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
Prop == IF FALSE THEN []TRUE ELSE [][x']_x0
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
