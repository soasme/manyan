---- MODULE CfgRowsSubst ----
\* Rows for an operator the configuration also substitutes, `F <- G`: the
\* rows stay (they are not made definitions) and the arguments tell them apart.
EXTENDS Naturals
CONSTANTS F(_)
VARIABLE x
G(a) == (a + 1) % 3
Init == x = 0
Next == x' = F(x)
Inv == x # 2
====
