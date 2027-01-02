---- MODULE ActCdotBadFact ----
\* As ActCdotBad, an operand reads the recursive operator: the module has no recursive function, so its names already stand for
\* the search's depth (Kinds.shift), and manyan-sem proof covers it. ActCdotBadFun is the near miss that stays not proved.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == ((x' = x + Fact(1)) \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
