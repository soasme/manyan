---- MODULE ActCdotBadDeep ----
\* As ActCdotBadFun, but an operand applies the recursive function deeper than manyan-sem evaluates (as Next does outside a
\* \cdot): it answers unknown, and proves nothing.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Count[n \in Nat] == IF n = 0 THEN 0 ELSE Count[n - 1] + 1
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == ((x' = x + Fact(1) /\ Count[5000] = 5000) \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
