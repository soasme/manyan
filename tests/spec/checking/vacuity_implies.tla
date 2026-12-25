\* options: -vacuity
\* semantics: TLC has no -vacuity
\* An implication of a property, not under [] or <>, is evaluated in the
\* initial state only: x = 2 there is false, though x is 2 in the third state,
\* so Top is warned of. Boxed, or ~>, x = 2 is looked for in every state, and
\* x = 0 holds at the start.
---- MODULE vacuity_implies ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x /\ WF_x(x' = (x + 1) % 3)
Top == (x = 2) => <>(x = 5)
Boxed == [](x = 2 => <>(x = 0))
Leads == (x = 2) ~> (x = 0)
Start == (x = 0) => <>(x = 2)
====
SPECIFICATION Spec
PROPERTY Top
PROPERTY Boxed
PROPERTY Leads
PROPERTY Start
