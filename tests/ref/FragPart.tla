---- MODULE FragPart ----
\* A whole tuple or record of set expressions as a value, compared (Core.eqPart, PartE): ref writes
\* the function out and keeps a member unevaluated where its set is, SUBSET {1, 1} enumerated and
\* Nat not. OutsideMember has a member that is no set expression (a function over Nat, read as kept unevaluated), OutsideIn is `\in` in a set of them (Core.memPart), OutsideNested and OutsideRecord have one in a tuple or a record
\* that is itself in a tuple or a record (`selfEq`: ref answers `e = e` of an expression written alike, whatever it is).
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
OutsideNested == <<<<[i \in Nat |-> i]>>>> = <<<<[i \in Nat |-> i]>>>>
OutsideRecord == [a |-> <<[i \in Nat |-> i]>>] = [a |-> <<[i \in Nat |-> i]>>]
ASSUME <<SUBSET {1}>> = <<SUBSET {1, 1}>>
ASSUME [a |-> SUBSET {1}] = [a |-> SUBSET {1, 1}]
====
