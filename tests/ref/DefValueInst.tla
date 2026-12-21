---- MODULE DefValueInst ----
EXTENDS Naturals
VARIABLE x
Big == 3
---- MODULE Inner ----
EXTENDS Naturals
Inc(a) == a + 1
====
I == INSTANCE Inner
Next == x' = IF x < Big THEN I!Inc(x) ELSE x
Init == x = 0
Inv == x <= 4
====
