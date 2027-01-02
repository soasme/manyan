---- MODULE ActCdotBadLet ----
\* As ActCdotBadFact, with a LET in the operand: the names stand for the search's depth, a LET's too, so manyan-sem proof covers it.
\* ActCdotBadFun is the near miss that stays not proved.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == (LET d == 1 IN (x' = x + d) \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
