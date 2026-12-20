---- MODULE OpBareN ----
\* Twice passed alone to Apply: for OpBare to instantiate with a parameter.
EXTENDS Naturals
CONSTANT C
VARIABLE v
Twice(a) == 2 * a + C
Apply(F(_), a) == F(a)
Next == v' = Apply(Twice, v) /\ v < 20
====
