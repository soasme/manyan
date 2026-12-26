---- MODULE Inner ----
EXTENDS Naturals
CONSTANT C
RECURSIVE R(_)
R(k) == IF k = 0 THEN 0 ELSE C + R(k - 1)
====
