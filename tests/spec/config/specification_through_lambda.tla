---- MODULE specification_through_lambda ----
\* A LAMBDA or LET operator passed on to an operator, naming a parameter of the operator around it.
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Step == x' = (x + 1) % 3 /\ y' = y /\ z' = z
Ap(F(_), v) == F(v)
H(a, b) == a /\ b
UseLambda(r) == Ap(LAMBDA a : a /\ r, x \in 0..1)
UseNamed(r) == Ap(LAMBDA a : H(a, r), y = 0)
UseLet(r) == LET G(a) == a /\ r IN Ap(G, z = 0)
Spec == UseLambda([][Step]_vars) /\ UseNamed(TRUE) /\ UseLet(WF_vars(Step))
Live == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY Live
