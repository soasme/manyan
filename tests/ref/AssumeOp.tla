---- MODULE AssumeOp ----
\* ASSUME over a CONSTANT operator, called as written: no name stands for the call, so what its
\* arguments are (a set ref keeps unevaluated, Nat) is read from the assumption itself.
EXTENDS Naturals
CONSTANT F(_), In(_, _), Ident(_)
Inc(n) == n + 1
Mem(a, b) == a \in b
Same(S) == S
ASSUME F(1) = 2
ASSUME \A n \in 1..3 : F(n) > n
ASSUME In(2, Nat)
ASSUME 3 \in Ident(Nat)
ASSUME Ident(Nat \ {5}) \subseteq Nat \/ In(0, Ident(Nat))
====
