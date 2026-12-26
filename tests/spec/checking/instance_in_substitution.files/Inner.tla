---- MODULE Inner ----
EXTENDS Naturals
CONSTANT C
RECURSIVE R(_)
R(k) == IF k = 0 THEN C ELSE R(k - 1)
====
