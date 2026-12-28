---- MODULE CfgRows ----
\* Constant operators the configuration gives row by row, as `Table`, of
\* two arguments and of strings: they are definitions with no `OTHER`.
EXTENDS Naturals
CONSTANTS Step(_, _), Tag(_)
VARIABLE x
Init == x = 0
Next == x' = Step(x, 1)
Inv == x \in 0..2 /\ Tag("a") = 7
Bad == x # 2
====
