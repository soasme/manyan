---- MODULE FcnLazyCallBad ----
\* FcnLazyCall's operators, one wrong claim each, in one assumption: it is FALSE only if each is.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
Pick(f, g, k) == g[f[k]]
Nest(f, k) == Pick(f, f, k)
Mk(k) == [i \in Nat |-> i + k]
ASSUME Pick(Id, Id, 2) = 3 \/ Pick(Sq, Sq, -2) = 4 \/ Nest(Id, 3) = 4 \/ Mk(2)[3] = 6 \/ Pick(Mk(1), Id, 2) = 4
====
