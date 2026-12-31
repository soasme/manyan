---- MODULE RecursiveUnfixedDomain ----
\* The set R draws from is Nat by another name: it may be kept unevaluated all
\* the same, so no fixed point is shown of R, and manyan-sem answers unknown.
EXTENDS Naturals
Counting == Nat
RECURSIVE R(_)
R(n) == {x \in Counting : x = n \/ ~(x \in R(n + 1))}
ASSUME 3 \in R(0)
====
