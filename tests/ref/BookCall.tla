---- MODULE BookCall ----
\* Specifying Systems 17.8, The Semantics of Instantiation: I!D(a, b) is D with
\* N's definitions expanded (17.5.3), each primed occurrence of a variable of N
\* in an ENABLED renamed to a symbol the ENABLED binds, then each other
\* substituted: the instance's parameters are then bound to a and b, which are
\* not substituted again, so a prime in an argument is the argument's.
EXTENDS Naturals
-------- MODULE N --------
VARIABLES u, v
\* p. 336: I!K == LAMBDA w : ENABLED ((w' = TRUE) /\ ($u' = FALSE))
K(w) == ENABLED (w' = TRUE /\ u' = FALSE)
\* p. 336: I!G == LAMBDA w, A : ENABLED (A \/ ({$u, w}' = {x, w}))
G(w, A) == ENABLED (A \/ ({u, w}' = {u, w}))
\* no prime of u is written here, so the instance keeps the substituted reading: ENABLED (x' = x /\ x = x)
H(w, A) == ENABLED (w' = u /\ A)
==========================
VARIABLE x
I == INSTANCE N WITH u <- x, v <- x
Init == x = FALSE
Next == UNCHANGED x
\* ENABLED (x' = TRUE /\ $u' = FALSE): TRUE
Var == I!K(x)
\* ENABLED (FALSE' = TRUE /\ $u' = FALSE), whose first conjunct is FALSE
Const == ~I!K(FALSE)
\* ENABLED (TRUE' = TRUE /\ $u' = FALSE): TRUE
ConstTrue == I!K(TRUE)
\* ENABLED (TRUE \/ ...) and ENABLED (FALSE \/ ({$u, x}' = {x, x})), where $u' = x and x' = x
GTrue == I!G(x, TRUE)
GFalse == I!G(x, FALSE)
\* ENABLED (x' = x /\ x = x), where the variable x is FALSE now: x' = x means x' = FALSE, TRUE
HAction == I!H(x, x = x)
\* ENABLED (x' = x /\ x # x), whose second conjunct is FALSE
HNever == ~I!H(x, x # x)
\* under connectives, through a name, and in an invariant and a property
Conn == I!K(x) /\ ~I!K(FALSE) /\ (I!G(x, FALSE) \/ FALSE) /\ (I!K(FALSE) => FALSE)
Via == I!K(x)
Name == Via
AlwaysVar == []Var
AlwaysConst == []Const
AlwaysConstTrue == []ConstTrue
AlwaysGTrue == []GTrue
AlwaysGFalse == []GFalse
AlwaysHAction == []HAction
AlwaysHNever == []HNever
AlwaysConn == []Conn
AlwaysName == []Name
====
