---- MODULE ActCdotLetFun ----
\* As ActCdotBadFun, an operand reads a recursive function, here one a LET defines, beside the recursive operator: proved.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == LET g[n \in 0..2] == IF n = 0 THEN 0 ELSE g[n - 1] + Fact(1) IN ((x' = x + g[2]) \cdot Inc) /\ x < 6
Spec == Init /\ [][Next]_x
====
