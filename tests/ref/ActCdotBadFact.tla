---- MODULE ActCdotBadFact ----
\* As ActCdotBad, an operand reads the recursive operator: the names stand for what an environment of the search's depth gives
\* them (Kinds.shift), so manyan-sem proof covers it.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == ((x' = x + Fact(1)) \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
