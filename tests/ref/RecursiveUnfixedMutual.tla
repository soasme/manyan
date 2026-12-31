---- MODULE RecursiveUnfixedMutual ----
\* R only grows, but through H, which applies R: a fixed point is shown of
\* one operator that uses itself (RecursiveUnfixed), not of two that use each
\* other, so manyan-sem answers unknown.
EXTENDS Naturals
RECURSIVE R(_), H(_)
R(n) == {x \in Nat : x = n \/ x \in H(n)}
H(n) == R(n + 1)
ASSUME 3 \in R(0)
====
