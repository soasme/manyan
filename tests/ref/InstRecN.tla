---- MODULE InstRecN ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Next == x' = Fact(x + 1)
====
