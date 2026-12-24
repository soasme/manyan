---- MODULE quantified_instance_init_violated ----
\* The second instance fails its initial predicate, after the first holds.
EXTENDS Naturals
VARIABLE cell
Init == cell = [w \in {1, 2} |-> w - 1]
Next == \E w \in {1, 2} : cell[w] = 0 /\ cell' = [cell EXCEPT ![w] = 1]
Spec == Init /\ [][Next]_cell
Part(n) == INSTANCE Bit WITH v <- cell[n]
Each == \A n \in {1, 2} : Part(n)!Whole
====
SPECIFICATION Spec
PROPERTY Each
CHECK_DEADLOCK FALSE
