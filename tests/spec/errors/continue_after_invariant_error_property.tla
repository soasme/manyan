---- MODULE continue_after_invariant_error_property ----
\* With -continue, the steps TLC checks again after an invariant fails to
\* evaluate violate the action property too, seen states' with them (#1258).
\* options: -continue
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \E k \in {1, 2, 3, 4} : x = 0 /\ x' = k
Inv == IF x = 2 THEN 1 \div 0 = 1 ELSE x # 3
P == [][x' \in {2, 4}]_x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
PROPERTY P
