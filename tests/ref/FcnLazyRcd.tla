---- MODULE FcnLazyRcd ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, put in a record
\* and a tuple: read back, applied, under DOMAIN, and compared.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
R == [f |-> Id, g |-> Sq]
T == <<Id, Sq>>
ASSUME R.f[3] = 3 /\ R.g[-3] = 9
ASSUME T[1][3] = 3 /\ T[2][-3] = 9
ASSUME 5 \in DOMAIN R.f /\ -1 \notin DOMAIN T[1] /\ -1 \in DOMAIN T[2]
ASSUME [R EXCEPT !.f = [i \in 1 .. 3 |-> i]].f # Id
ASSUME R.f # [i \in 1 .. 3 |-> i] /\ T[2] # [i \in 1 .. 2 |-> i * i]
ASSUME R # [f |-> [i \in 1 .. 3 |-> i], g |-> Sq]
====
