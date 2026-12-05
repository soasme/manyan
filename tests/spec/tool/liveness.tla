---- MODULE liveness ----
\* options: -tool
\* A temporal property violated by a behavior that loops: the state it
\* goes back to is a message of class state too.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 5)
====
SPECIFICATION Spec
PROPERTY Prop
