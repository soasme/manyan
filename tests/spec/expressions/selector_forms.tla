---- MODULE selector_forms ----
\* A selector of a definition that is itself one, !@ and !(x) of a LAMBDA,
\* and a subexpression of a parameterised instance's definition passed as
\* an operator, as TLC (#819).
EXTENDS Naturals, TLC
Base == (10 - 3) * 2
Alias == Base!1
Again == Alias!1
Ap(F(_), q) == F(q)
Lam == Ap(LAMBDA p : p + 1, 3)
ASSUME PrintT(<<Alias!1, Alias!1!1, Alias!1!2, Again!1!1>>)
ASSUME PrintT(<<Lam!1!(10), Ap(Lam!1!@, 6), Ap(Lam!1!@!1, 6)>>)

Ap3(F(_, _, _), p, q, r) == F(p, q, r)
I(n) == INSTANCE selector_forms_sub WITH c <- n
W(G(_)) == INSTANCE selector_forms_use WITH F <- G
ASSUME PrintT(<<Ap3(I!Sum!@, 4, {}, 2), Ap(I!Plus!1, 4), W(I!Read!lab)!Val>>)
====
