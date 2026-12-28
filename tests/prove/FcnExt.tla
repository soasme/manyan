---- MODULE FcnExt ----
\* open:
\* A row replaced by another differs from the old one only where the two differ.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
vars == counter
TypeOK == counter \in [Node -> [Node -> Nat]]
Gossip(n, o) ==
  LET Max(a, b) == IF a > b THEN a ELSE b IN
  counter' = [counter EXCEPT ![o] = [v \in Node |-> Max(counter[n][v], counter[o][v])]]
LEMMA Moves ==
  ASSUME NEW n \in Node, NEW o \in Node, TypeOK, <<Gossip(n, o)>>_counter
  PROVE \E v \in Node : counter[o][v] < counter[n][v]
  BY DEF Gossip, TypeOK
====
