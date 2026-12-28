---- MODULE fairness_instance_subscript ----
\* A parametrised instance in the subscript of WF_ and SF_ (#1112).
EXTENDS Naturals
VARIABLE a
I(k) == INSTANCE fairness_instance_subscript_base WITH q <- a, N <- k
Init == a = 0
Spec == Init /\ [][I(2)!A]_a /\ WF_I(2)!w(I(2)!A) /\ SF_I(2)!W(1)(I(2)!A)
Prop == <>(a = 2) /\ WF_I(2)!M!u(I(2)!A)
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
