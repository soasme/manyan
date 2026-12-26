---- MODULE nested_fairness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {0, 1}
        \/ x = 1 /\ x' = 0
Spec == Init /\ [][Next]_x
\* []<>(a /\ <>b) is []<>a /\ []<>b, checked as the two.
Prop == ~[]<>(x = 1 /\ <>(<>(x = 1) /\ <>(x # 1)))
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
