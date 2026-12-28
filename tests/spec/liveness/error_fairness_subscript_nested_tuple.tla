---- MODULE error_fairness_subscript_nested_tuple ----
\* A fairness subscript of nested tuples lists each tuple's position.
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ y' = y
        \/ x = 2 /\ x' = 0 /\ y' = (y + 1) % 2
Spec == Init /\ [][Next]_<<x,y>>
Aq == x < 2 /\ x' = x + 1
P == WF_<<x,<<y,x>>>>(Aq)
====
SPECIFICATION Spec
PROPERTY P
