---- MODULE RecursiveUnfixedNotVia ----
\* R is not monotone: the negation is a helper's, not the connective's, so
\* no fixed point is shown, and manyan-sem answers unknown, not what the
\* finite expansion of 3 \in R(0) finds (which RecursiveUnfixedNot's does too).
EXTENDS Naturals
Not(b) == ~b
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ Not(x \in R(n + 1))}
ASSUME 3 \in R(0)
====
