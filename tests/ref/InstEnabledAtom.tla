---- MODULE InstEnabledAtom ----
\* An instance's ENABLED inside a larger atom is read through the twin of its
\* action, as a whole atom is (Specifying Systems 17.8, #289): I!E is TRUE here,
\* x' and y' being apart in the instance though both stand for z.
EXTENDS Naturals
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
Init == z = 0
Next == z' = (z + 1) % 2
Spec == Init /\ [][Next]_z
Both == []((I!E) /\ z \in {0, 1})
NotE == [](~I!E)
Impl == [](I!E => z < 2)
Iff == [](I!E <=> z \in {0, 1})
====
