---- MODULE FcnLazyRcdBad ----
\* FcnLazyRcd's functions, one wrong claim each, in one assumption: it is FALSE only if each is.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
R == [f |-> Id, g |-> Sq]
T == <<Id, Sq>>
ASSUME R.f[3] = 4 \/ T[2][-3] = -9 \/ -1 \in DOMAIN R.f \/ 5 \notin DOMAIN T[1]
  \/ R.f = [i \in 1 .. 3 |-> i] \/ T[2] = [i \in 1 .. 2 |-> i * i]
====
