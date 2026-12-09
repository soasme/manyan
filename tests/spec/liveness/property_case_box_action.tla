---- MODULE property_case_box_action ----
\* semantics: a CASE whose guards are constants is the arm of its first
\* guard true, as an IF is its branch, so the property is [][x']_x0, an
\* action property violated on the first step. TLC takes the CASE to its
\* tableau, which cannot take [][A]_v, and rejects it: "Temporal formulas
\* containing actions must be of forms <>[]A or []<>A." (tlaplus/tlaplus#1389).
\* options: -deadlock
EXTENDS Naturals
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
N == 2
Prop == CASE FALSE -> []TRUE
          [] N > 1 -> [][x']_x0
          [] OTHER -> <>FALSE
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
