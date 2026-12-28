---- MODULE FcnExtBad ----
\* open: Moves
\* FcnExt with the step allowed to stutter: the row may stay.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
vars == counter
TypeOK == counter \in [Node -> [Node -> Nat]]
Gossip(n, o) ==
  LET Max(a, b) == IF a > b THEN a ELSE b IN
  counter' = [counter EXCEPT ![o] = [v \in Node |-> Max(counter[n][v], counter[o][v])]]
LEMMA Moves ==
  ASSUME NEW n \in Node, NEW o \in Node, TypeOK, [Gossip(n, o)]_counter
  PROVE \E v \in Node : counter[o][v] < counter[n][v]
  BY DEF Gossip, TypeOK
====
