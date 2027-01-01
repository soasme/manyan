---- MODULE InstEnabledAtomBad ----
\* The near miss of InstEnabledAtom: an instance's ENABLED under a quantifier is read through the twin of
\* its action by manyan-sem but not by the proofs, so none of these is proved, though each has the
\* answer of its unquantified twin.
EXTENDS Naturals
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
Init == z = 0
Next == z' = (z + 1) % 2
Spec == Init /\ [][Next]_z
Some == \E i \in {0, 1} : I!E
Quant == [](\E i \in {0, 1} : I!E /\ z \in {0, 1})
Nested == [](\E i \in {0, 1} : I!E => z < 2)
====
