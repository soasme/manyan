---- MODULE ActCdotBadInline ----
\* As ActCdotBad, an operand written out: it mentions only names the module does not define, so it is proved too.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == (Inc \cdot (x' = x + 1)) /\ x < 4
Spec == Init /\ [][Next]_x
====
