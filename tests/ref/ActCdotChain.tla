---- MODULE ActCdotChain ----
\* As ActCdotBadFact, an operand reads a definition that reads another (One), beside the recursive operator: proved. TLC runs \cdot
\* only with -Dtlc2.tool.impl.Tool.cdot=true, and answers as here. ActCdotBadFun is the near miss that stays not proved.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
One == Fact(1)
Up == x' = x + One
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == (Up \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
