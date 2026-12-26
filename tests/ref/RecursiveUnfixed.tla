---- MODULE RecursiveUnfixed ----
\* R(0) is fixed by no finite expansion, yet TLC and ref model find 3 in it.
\* R only grows, so a fixed point exists (the least one), and ref's finite
\* evaluation finds 3 in every one: ref proof proves it.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}
ASSUME 3 \in R(0)
====
