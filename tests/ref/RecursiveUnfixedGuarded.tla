---- MODULE RecursiveUnfixedGuarded ----
\* R is guarded and is not monotone: R(n) is fixed by expanding down to
\* R(0) for a number n, but a non-number v with v - 1 = v has R(v) no
\* fixed point may give (~(x \in R(v)) asks for a set that is not its own
\* complement), so manyan-sem answers unknown, though 3 \in R(2) is fixed.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == IF n = 0 THEN {} ELSE {x \in Nat : ~(x \in R(n - 1))}
ASSUME 3 \in R(2)
====
