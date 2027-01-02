---- MODULE BookLambdaRecFun ----
\* BookLambdaRec beside a recursive function that is read too (Count, by Next), where \cdot is read beside a recursive operator:
\* the function is not of the fragment there, so the module is not proved.
EXTENDS Naturals
-------- MODULE N --------
VARIABLES u, v
P(Op(_)) == ENABLED (Op(u) /\ u' = FALSE)
==========================
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Count[n \in Nat] == IF n = 0 THEN 0 ELSE Count[n - 1] + 1
I == INSTANCE N WITH u <- x, v <- x
Stay == x' = x
Init == x = FALSE
Next == (Stay \cdot Stay) /\ Count[2] = 2
Own == I!P(LAMBDA y : y' = TRUE)
Clash == ~I!P(LAMBDA y : y' = TRUE /\ y' = FALSE)
====
