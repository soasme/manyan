---- MODULE BookLambdaRec ----
\* BookLambda (Specifying Systems 17.8, which TLC does not follow there) beside a recursive operator and a \cdot: an instance's marked
\* ENABLED called with an operator argument is proved, the module having no recursive function, so its names stand for the search's depth.
EXTENDS Naturals
-------- MODULE N --------
VARIABLES u, v
P(Op(_)) == ENABLED (Op(u) /\ u' = FALSE)
==========================
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
I == INSTANCE N WITH u <- x, v <- x
Stay == x' = x
Init == x = FALSE
Next == Stay \cdot Stay
Own == I!P(LAMBDA y : y' = TRUE)
Clash == ~I!P(LAMBDA y : y' = TRUE /\ y' = FALSE)
====
