---- MODULE Symmetry ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Worker
VARIABLES busy, served
Init == busy = {} /\ served = 0
Take(w) == w \notin busy /\ busy' = busy \cup {w} /\ UNCHANGED served
Leave(w) == w \in busy /\ busy' = busy \ {w} /\ served' = served + 1
Next == \E w \in Worker : Take(w) \/ Leave(w)
Alike == Permutations(Worker)
Seen == <<busy, served % 3>>
Few == served <= 5
OneAtATime == Cardinality(busy') <= Cardinality(busy) + 1 /\ served' <= served + 1
Shown == [idle |-> Cardinality(Worker \ busy), served |-> served]
NotAll == busy # Worker \/ served < 2
====
