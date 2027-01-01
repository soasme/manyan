---- MODULE CfgRowsSubst ----
\* Rows for an operator the configuration also substitutes, `F <- G`: as in
\* TLC, `G` replaces the rows. Here `G` agrees with them (CfgRowsSubstWins: not).
EXTENDS Naturals
CONSTANTS F(_)
VARIABLE x
G(a) == (a + 1) % 3
Init == x = 0
Next == x' = F(x)
Inv == x # 2
====
