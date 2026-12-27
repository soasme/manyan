---- MODULE FragPartLazy ----
\* A whole function [x \in S |-> e] with e a set expression over a set ref keeps unevaluated (Nat, Int, SUBSET T), compared
\* (PartL.fcn; Equal is violated, its verdict proved too): ref does not enumerate it, so `=` finds it apart from a function
\* written out, whose domain is finite, and answers of two such functions only that `e = e`.
\* OutsideBody and OutsideApart have a body that is no set expression.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
SameNat == [i \in Nat |-> SUBSET {i}] = [i \in Nat |-> SUBSET {i}]
NotApart == ~([i \in Nat |-> SUBSET {i}] # [i \in Nat |-> SUBSET {i}])
SameBig == [i \in SUBSET (1..30) |-> {i}] = [i \in SUBSET (1..30) |-> {i}]
SameSub == [i \in SUBSET Nat |-> {i}] = [i \in SUBSET Nat |-> {i}]
ApartTuple == [i \in Nat |-> SUBSET {n}] # <<SUBSET {n}>>
ApartFcn == [i \in Nat |-> SUBSET {i}] # [i \in {1, 2} |-> SUBSET {i}]
ApartRecord == [i \in Nat |-> SUBSET {n}] # [a |-> SUBSET {n}]
ApartMember == [i \in Nat |-> SUBSET {n}] # <<Nat>>
ApartInt == [i \in Int |-> SUBSET {i}] # [i \in {1} |-> SUBSET {i}]
Equal == [i \in Nat |-> SUBSET {n}] = <<SUBSET {n}>>
OutsideBody == [i \in Nat |-> [j \in Nat |-> j]] = [i \in Nat |-> [j \in Nat |-> j]]
OutsideApart == [i \in Nat |-> [j \in Nat |-> j]] # <<1>>
ASSUME [i \in Nat |-> SUBSET {i}] # <<{1}>>
====
