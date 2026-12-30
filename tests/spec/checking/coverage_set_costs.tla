---- MODULE coverage_set_costs ----
\* options: -coverage 1
\* TLC charges a set written out wherever it is enumerated: through a
\* definition, \union, \subseteq, CHOOSE, quantifiers of several names
EXTENDS Naturals
VARIABLES x, s
Ops == {x + 1, x + 2}
Init == x = 0 /\ s = {}
Next == /\ x < 3
        /\ \E o \in Ops : s' = s \union {o}
        /\ x' = IF /\ \E e \in {1, 2, 3, 4} : e > 2
                   /\ \A a \in {1, 2}, b \in {3, 4, 5} : a < b
                   /\ {1, 2} \subseteq Ops \union {0, 2, 3}
                   /\ (CHOOSE e \in {1, 2, 3} : e > 1) = 2
                THEN x + 1 ELSE x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
