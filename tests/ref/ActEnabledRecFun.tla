---- MODULE ActEnabledRecFun ----
\* An ENABLED in the body of a recursive function (g, which a LET defines) beside a recursive operator (Fact): the function is
\* carried to the depth ENABLED is searched at, so manyan-sem proof covers it.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + Fact(1)
Init == x = 0
Next == LET g[n \in 0..2] == IF n = 0 THEN 0 ELSE IF ENABLED Inc THEN g[n - 1] + 1 ELSE 0 IN x' = x + g[2] /\ x < 4
Spec == Init /\ [][Next]_x
====
