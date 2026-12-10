---- MODULE FcnProduct ----
\* A function of two arguments: over a product.
EXTENDS Naturals
VARIABLE x
Floor == 1..3
Dir[a, b \in Floor] == IF b > a THEN "Up" ELSE "Down"
Dist[a, b \in Floor] == IF a > b THEN a - b ELSE b - a
Init == x = 1
Next == \E f \in Floor : Dist[x, f] = 1 /\ Dir[x, f] = "Up" /\ x' = f
Spec == Init /\ [][Next]_x
Inv == x \in Floor /\ Dir[x, 3] = IF x = 3 THEN "Down" ELSE "Up"
====
