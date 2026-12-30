---- MODULE AssumeOpBad ----
\* The Bad twin of AssumeOp: 5 is outside Nat \ {5}, so the last claim is FALSE and is proved so.
EXTENDS Naturals
CONSTANT In(_, _), Ident(_)
Mem(a, b) == a \in b
Same(S) == S
ASSUME In(2, Nat)
ASSUME 5 \in Ident(Nat \ {5})
====
