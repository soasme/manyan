---- MODULE ActCdotBadLet ----
\* As ActCdotBad, with a LET: the names stand for what an environment of the search's depth gives them (Kinds.shift), so
\* manyan-sem proof covers it.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == (LET d == 1 IN (x' = x + d) \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
