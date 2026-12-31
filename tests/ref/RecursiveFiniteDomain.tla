---- MODULE RecursiveFiniteDomain ----
\* A recursive operator that applies itself in a function or a set formed from
\* the elements of a finite set: manyan-sem evaluates it of every element at
\* once, so expanding it ends and its answers are kept.
EXTENDS Naturals
RECURSIVE T(_), U(_)
T(n) == IF n = 0 THEN 0 ELSE [i \in {1, 2} |-> T(n - 1)][1] + 1
U(n) == IF n = 0 THEN 0 ELSE LET s == {U(n - 1) + i : i \in 1 .. 2} IN CHOOSE v \in s : \A w \in s : v <= w
ASSUME T(3) = 3
ASSUME U(3) = 3
====
