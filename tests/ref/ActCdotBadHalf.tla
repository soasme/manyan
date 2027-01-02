---- MODULE ActCdotBadHalf ----
\* As ActCdotBadFun, but the recursive function recurses on n \div 2, not on n - j: TLA+ gives it values only where some function
\* satisfies its definition, so manyan-sem answers unknown and proves nothing.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Half[n \in Nat] == IF n = 0 THEN 0 ELSE Half[n \div 2] + 1
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == ((x' = x + Fact(1) + Half[0]) \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
