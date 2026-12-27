---- MODULE FragPartFcn ----
\* A whole function [x \in S |-> e] with e a set expression as a value, compared (PartE.fcn; Differs is violated, its verdict proved too): ref writes
\* the function out over its enumerated domain and keeps a member unevaluated where its set is.
\* OutsideDomain has a domain ref keeps unevaluated (Nat), which PartL.fcn covers (FragPartLazy); OutsideMember a member that is no set expression.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
SameFcn == [i \in {1, 2} |-> SUBSET {i, n}] = [j \in {2, 1} |-> SUBSET {j, n, n}]
OtherFcn == [i \in {1, 2} |-> SUBSET {i}] # [i \in {1, 2} |-> SUBSET {i + 1}]
Differs == [i \in {1, 2} |-> SUBSET {i}] = [i \in {1, 2} |-> SUBSET {i + 1}]
OtherDomain == [i \in {1, 2} |-> SUBSET {n}] # [i \in {1, 3} |-> SUBSET {n}]
AsTuple == [i \in {1} |-> SUBSET {n}] = <<SUBSET {n, n}>>
Unevaluated == [i \in {1, 2} |-> Nat] # [i \in {1, 2} |-> SUBSET {i}] /\ [i \in 1..n |-> SUBSET Nat] = [i \in 1..n |-> SUBSET Nat]
OutsideDomain == [i \in Nat |-> SUBSET {i}] = [i \in Nat |-> SUBSET {i}]
OutsideMember == [i \in {1} |-> [j \in Nat |-> j]] = [i \in {1} |-> [j \in Nat |-> j]]
ASSUME [i \in {1, 2} |-> SUBSET {i}] = [i \in {1, 2} |-> SUBSET {i, i}]
ASSUME [i \in {1, 2} |-> SUBSET {i}] # [i \in {1, 2} |-> SUBSET {i + 1}]
====
