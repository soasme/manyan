---- MODULE UpdateReadBad ----
\* open: Changes
\* UpdateRead with the row kept where it is smaller.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
TypeOK == counter \in [Node -> [Node -> Nat]]
Gossip(n, o) ==
  counter' = [counter EXCEPT ![o] =
    [v \in Node |-> IF counter[n][v] > counter[o][v] THEN counter[n][v] ELSE counter[o][v]]]
LEMMA Changes ==
  ASSUME NEW n \in Node, NEW o \in Node, NEW v \in Node, TypeOK,
         counter[o][v] <= counter[n][v]
  PROVE [counter EXCEPT ![o] =
    [w \in Node |-> IF counter[n][w] > counter[o][w] THEN counter[n][w] ELSE counter[o][w]]][o][v]
    # counter[o][v]
  BY DEF TypeOK
====
