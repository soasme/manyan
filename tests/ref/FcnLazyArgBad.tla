---- MODULE FcnLazyArgBad ----
\* FcnLazyArg's functions, one wrong claim each, in one assumption: it is FALSE only if each is.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
At(f, k) == f[k]
Dom(f) == DOMAIN f
Upd(f, k, v) == [f EXCEPT ![k] = v]
ASSUME At(Id, 3) = 4 \/ -1 \in Dom(Id) \/ 5 \notin Dom(Id) \/ At(Sq, -3) = -9
  \/ At(Upd(Id, 2, 7), 3) = 7 \/ At(Upd(Id, 2, 7), 2) = 2
====
