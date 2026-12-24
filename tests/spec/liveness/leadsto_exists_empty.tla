\* As TLC, \E over a set with no elements in a temporal formula is FALSE,
\* whatever its body's level, so (\E q \in {} : x = q) ~> Q holds and Q,
\* which would fail to evaluate, is never evaluated (#255).
---- MODULE leadsto_exists_empty ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
P == (\E q \in {} : x = q) ~> (x \in 1)
R == []<>(\A q \in {}, r \in {1} : x = q)
====
SPECIFICATION Spec
PROPERTY P R
