---- MODULE ActCdotBad ----
\* ActCdot in a module with a recursive operator no operand of \cdot reads: the search moves the claim's names to its
\* own depth, which the operands' definition, reading no definition, is the same at, so manyan-sem proof covers it.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == (Inc \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
