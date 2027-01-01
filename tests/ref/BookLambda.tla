---- MODULE BookLambda ----
\* Specifying Systems 17.8, The Semantics of Instantiation: I!D(a) is D with N's
\* definitions expanded (17.5.3), each primed occurrence of a variable of N in
\* an ENABLED renamed to a symbol the ENABLED binds, then each other
\* substituted: the parameters are then bound to the arguments, which are not
\* substituted again, so a prime in a LAMBDA's body is the argument's.
EXTENDS Naturals
-------- MODULE N --------
VARIABLES u, v
\* p. 336: I!P == LAMBDA Op : ENABLED (Op(x) /\ ($u' = FALSE))
P(Op(_)) == ENABLED (Op(u) /\ u' = FALSE)
P2(Op(_, _), w) == ENABLED (Op(u, w) /\ w' = TRUE /\ u' = FALSE)
==========================
VARIABLE x
I == INSTANCE N WITH u <- x, v <- x
Init == x = FALSE
Next == UNCHANGED x
\* ENABLED (x' = TRUE /\ $u' = FALSE): TRUE
Own == I!P(LAMBDA y : y' = TRUE)
\* ENABLED (x' = TRUE /\ x' = FALSE /\ $u' = FALSE), whose first two conjuncts clash
Clash == ~I!P(LAMBDA y : y' = TRUE /\ y' = FALSE)
\* ENABLED (x' = ~x /\ x' = TRUE /\ $u' = FALSE), where x is FALSE now: TRUE
Second == I!P2(LAMBDA y, z : y' = ~z, x)
\* ENABLED (x' = x /\ x' = TRUE /\ $u' = FALSE), where x is FALSE now: FALSE
Differs == ~I!P2(LAMBDA y, z : y' = z, x)
\* under connectives, and through a name
Conn == Own /\ Clash /\ (Second \/ FALSE) /\ (Differs => Own)
Via == I!P(LAMBDA y : y' = TRUE)
Name == Via
AlwaysOwn == []Own
AlwaysClash == []Clash
AlwaysSecond == []Second
AlwaysDiffers == []Differs
AlwaysConn == []Conn
AlwaysName == []Name
====
