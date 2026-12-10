---- MODULE FairEach ----
\* Fairness for each of two counters: its atoms bind i.
EXTENDS Naturals
VARIABLE c
Init == c = [i \in 1..2 |-> 0]
Flip(i) == c' = [c EXCEPT ![i] = 1 - @]
Next == \E i \in 1..2 : Flip(i)
Spec == Init /\ [][Next]_c /\ \A i \in 1..2 : WF_c(Flip(i))
Each == \A i \in 1..2 : []<>(c[i] = 1)
Both == []<>(c[1] = 1 /\ c[2] = 1)
====
