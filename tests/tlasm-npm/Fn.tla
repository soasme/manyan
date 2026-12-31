---- MODULE Fn ----
EXTENDS Functions, Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == /\ IsInjective([i \in 1..3 |-> i])
       /\ Range([i \in 1..3 |-> i * 2]) = {2,4,6}
       /\ Restrict([i \in 1..3 |-> i], {1,2}) = [i \in {1,2} |-> i]
       /\ AntiFunction([i \in 1..3 |-> i]) = [i \in 1..3 |-> i]
====
