---- MODULE HigherOrder2Bad ----
\* An operator passed on through two operators that take one: B hands its
\* parameter G to A, which applies it, and a LAMBDA is B's argument.
EXTENDS Naturals
VARIABLE x
Step == LET A(F(_), a) == F(a)
        IN LET B(G(_), a) == A(G, a) + 1
           IN B(LAMBDA y : y + 1, x)
Init == x = 0
Next == x < 4 /\ x' = Step - 1
Inv == x \in 0..3
====
