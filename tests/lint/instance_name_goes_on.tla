---- MODULE instance_name_goes_on ----
\* As SANY: an instance named as an expression is an error that goes on,
\* at its name, or of its arguments' number, of none given too; and TRUE,
\* FALSE, BOOLEAN and STRING are names a substitution may target, an error
\* as it resolves. (make fuzz-lint-oracle seeds 1230 and 1233.)
EXTENDS Naturals
VARIABLE s
I == INSTANCE Inner WITH c <- 1
J(a) == INSTANCE Inner WITH c <- a
K == INSTANCE Inner WITH c <- s, STRING <- s
A == I + U
B == J + U
C == J(1) + U
====
