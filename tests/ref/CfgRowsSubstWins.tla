---- MODULE CfgRowsSubstWins ----
\* Rows for an operator the configuration also substitutes, `F <- G`: as in
\* TLC, `G` replaces the rows, so `F(x)` is 5 whatever the rows say.
EXTENDS Naturals
CONSTANTS F(_)
VARIABLE x
G(a) == 5
Init == x = 0
Next == x' = F(x)
Inv == x # 2
====
