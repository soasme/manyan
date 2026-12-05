---- MODULE stuttering ----
\* options: -tool
\* A behavior that ends stuttering, without fairness: the warning on it
\* is framed with its own code, and no trailer on turning warnings off.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == <>(x = 5)
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
