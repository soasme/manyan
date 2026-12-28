\* options: -vacuity
\* semantics: TLC has no -vacuity
\* A(0) and A(1) fire, A(5) never does: it is told of at its call, though A(0)
\* and A(1) share its body.
---- MODULE vacuity_calls ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
A(p) == x = p /\ x' = x + 1 /\ UNCHANGED y
Next == A(0) \/ A(1) \/ A(5)
Spec == x = 0 /\ y = 0 /\ [][Next]_vars
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
