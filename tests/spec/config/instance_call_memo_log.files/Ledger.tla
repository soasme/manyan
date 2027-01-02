---- MODULE Ledger ----
EXTENDS Naturals, Sequences
CONSTANT Limit
\* Loops over a sequence of records.
Total(log) == LET F[i \in 0..Len(log)] == IF i = 0 THEN 0 ELSE F[i-1] + log[i].amt IN F[Len(log)]
Ok(log) == \A i \in 1..Len(log) : log[i].amt <= Limit /\ \A j \in 1..i : log[j].id <= log[i].id
====
