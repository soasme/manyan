---- MODULE let_shadows_formal ----
\* A LET operator of the name of a parameter or another kind of symbol is
\* also multiply defined, as SANY; a function is not.
EXTENDS Naturals
Glob == 1
Fn(a) == a
Scale(amount, unit) == LET unit == 2 IN amount * unit
S2(amount) == LET amount == 2 IN amount
S3(amount) == LET Glob == 2 IN Glob
S3b(amount) == LET Glob(x) == 2 IN Glob(1)
S3c(amount) == LET Fn == 2 IN Fn
S3d(amount) == LET Fn[x \in {1}] == 2 IN Fn[1]
S4(a) == LET f(a) == a IN f(1)
S5(a) == LET f(b) == LET a == 2 IN a IN f(1)
S6(a) == LET g[a \in {1}] == 1 IN 2
S7(a, F(_)) == LET F == 2 IN F
S7b(a, F(_)) == LET F(x) == 2 IN F(1)
S7c(a, F(_)) == LET F[x \in {1}] == 2 IN F[1]
S8(a) == \E a \in {1} : TRUE
S9(a) == LET b == 1 b == 2 IN b
S9b(a) == LET b == 1 b(x) == 2 IN b(1)
S10 == LET b == 1 IN LET b == 2 IN b
S11(a) == LET a(c) == 2 IN a(1)
S12(g) == LET g[x \in {1}] == 1 IN 2
THEOREM T == ASSUME NEW c PROVE TRUE
<1>a. DEFINE c == 1
<1>b. DEFINE Glob == 1
<1>q. QED
====
