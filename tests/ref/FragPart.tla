---- MODULE FragPart ----
\* A whole tuple or record of set expressions as a value, compared (Core.eqPart, PartE): ref writes
\* the function out and keeps a member unevaluated where its set is, SUBSET {1, 1} enumerated and
\* Nat not. OutsideMember has a member that is no set expression (a function over Nat, read as kept unevaluated), OutsideIn is `\in` in a set of them (Core.memPart).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
SameTuple == <<SUBSET {n}>> = <<SUBSET {n, n}>>
SameRecord == [a |-> SUBSET {n}, b |-> {}] = [b |-> {}, a |-> SUBSET {n, n}]
OtherTuple == <<SUBSET {n}>> # <<SUBSET {n + 1}>>
Unevaluated == <<Nat, SUBSET {n}>> # <<SUBSET {n}, Nat>> /\ <<SUBSET Nat>> = <<SUBSET Nat>>
OutsideMember == <<[i \in Nat |-> i]>> = <<[i \in Nat |-> i]>>
OutsideIn == <<SUBSET {n}>> \in {<<SUBSET {n}>>}
ASSUME <<SUBSET {1}>> = <<SUBSET {1, 1}>>
ASSUME [a |-> SUBSET {1}] = [a |-> SUBSET {1, 1}]
====
