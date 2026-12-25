\* options: -vacuity
\* semantics: TLC has no -vacuity
\* A(q) fires for q = 0 and 1, never for q = 7, which is told of at the call.
\* Not named vacuity*: the mutation check of -vacuity replaces the whole of A(q).
---- MODULE calls_binding_vacuity ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
A(p) == x = p /\ x' = x + 1 /\ UNCHANGED y
Next == \E q \in {0, 1, 7} : A(q)
Spec == x = 0 /\ y = 0 /\ [][Next]_vars
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
