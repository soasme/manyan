---- MODULE ArrowCase ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
\* a CASE of temporal formulas on the right of -+->: its guards leave no value open
Total == (Init /\ [][Next]_x) -+-> (CASE x = 0 -> []TRUE [] OTHER -> []TRUE)
Arms == (Init /\ [][Next]_x) -+-> (CASE x = 0 -> [](x < 3) [] OTHER -> [](x < 3))
\* no OTHER: the value is open at x = 1
Gap == (Init /\ [][Next]_x) -+-> (CASE x = 0 -> []TRUE)
====
