---- MODULE InstEnabledAtomBad ----
\* The quantified twin of InstEnabledAtom: an instance's ENABLED under a bounded quantifier is read through the twin of
\* its action by manyan-sem and by the proofs alike, so each of these has the answer of its unquantified twin and is
\* proved. Where the set is not enumerated, or the instance has a parameter, nothing is claimed (InstEnabledQuantOpen).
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
