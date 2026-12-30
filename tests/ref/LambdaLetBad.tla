---- MODULE LambdaLetBad ----
\* A LAMBDA passed through a LET operator that takes an operator: Twice
\* applies its parameter F, which the call gives as a LAMBDA, to a value.
EXTENDS Naturals
VARIABLE x
Step == LET Twice(F(_), a) == F(F(a))
        IN Twice(LAMBDA y : y + 1, x)
Init == x = 0
Next == x < 4 /\ x' = Step - 1
Inv == x \in 0..3
====
