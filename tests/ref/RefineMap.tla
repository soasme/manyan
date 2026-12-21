---- MODULE RefineMap ----
\* A refinement mapping: the property Q!Spec, of RefineMapN with its
\* variable c substituted by an expression of the state, proved as written.
EXTENDS Naturals
VARIABLE x
Q == INSTANCE RefineMapN WITH c <- x \div 2
Init == x = 0
Next == x < 5 /\ x' = x + 2
Spec == Init /\ [][Next]_x
Refines == Q!Spec
====
