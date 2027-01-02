---- MODULE memo_cost ----
\* A call on a large argument is kept for as long as keeping it costs less
\* than evaluating it again would: Has, whose body stops at the first match
\* of a large sequence, is not kept past its 256th call, and Total, whose
\* body goes over all of it, is. Each call gives what TLC computes.
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Big == [i \in 1..40 |-> [n |-> i, s |-> {i, i + 1}]]
Has(seq, n) == \E i \in 1..Len(seq) : seq[i].n = n
Total(seq, k) == Cardinality({<<i, j>> \in (1..Len(seq)) \X (1..Len(seq)) : seq[i].n + seq[j].n = k})
Init == x = 1
Next == x' = IF x < 600 THEN x + 1 ELSE x
Inv == /\ Has(Big, 1 + (x % 40)) /\ ~Has(Big, 41 + (x % 3))
       /\ Total(Big, 2 + (x % 5)) = Total(Big, 2 + (x % 5))
====
INIT Init
NEXT Next
INVARIANT Inv
