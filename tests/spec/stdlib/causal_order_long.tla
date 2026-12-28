---- MODULE causal_order_long ----
\* VectorClocks' CausalOrder sorts a log as TLC's Java does, instead of
\* searching every arrangement of it, which a dozen events never ended. (#1365)
EXTENDS Naturals, Sequences, TLC, VectorClocks
\* one chain: each event has seen all before it, so only one order is causal
\* SubSeq: TLC's Java takes a tuple, and fails on a function written otherwise
Chain == SubSeq([i \in 1..24 |->
            LET k == 25 - i IN
            [n |-> k, who |-> IF k % 2 = 1 THEN "a" ELSE "b",
             clock |-> "a" :> (k + 1) \div 2 @@ (IF k = 1 THEN <<>> ELSE "b" :> k \div 2)]], 1, 24)
Sorted(L) == CausalOrder(L, LAMBDA m : m.clock, LAMBDA m : m.who, LAMBDA c : DOMAIN c)
ASSUME PrintT([i \in 1..24 |-> Sorted(Chain)[i].n])
\* concurrent events: what holds of every causal order
Both == <<[n |-> 1, who |-> "a", clock |-> "a" :> 2 @@ "b" :> 1], [n |-> 2, who |-> "b", clock |-> "b" :> 1],
          [n |-> 3, who |-> "c", clock |-> "c" :> 1], [n |-> 4, who |-> "a", clock |-> "a" :> 1]>>
ASSUME PrintT(<<Len(Sorted(Both)), IsCausalOrder(Sorted(Both), LAMBDA m : m.clock), Sorted(<<>>)>>)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
