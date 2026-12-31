---- MODULE InstEnabledQuant ----
\* An instance's ENABLED under a bounded quantifier is read through the twin of its action, as under a connective
\* is (InstEnabledAtom): I!E is TRUE here, x' and y' being apart in the instance though both stand for z, whichever
\* member the bound name has. A bound name the instance's action does not read is no obstacle; one the body reads is
\* none either.
EXTENDS Naturals
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
Init == z = 0
Next == z' = (z + 1) % 2
Spec == Init /\ [][Next]_z
All == \A i \in {0, 1} : I!E
Reads == \E i \in {0, 1} : I!E /\ i = z
Weak == \A i \in {0, 1} : I!E => i \in Nat
None == \A i \in {} : ~I!E
Nest == \A i \in {0, 1} : \E j \in {0, 1} : I!E /\ i = j
Box == [](\A i \in {0, 1} : I!E)
====
