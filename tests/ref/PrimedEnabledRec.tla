---- MODULE PrimedEnabledRec ----
\* (ENABLED A)' in a module that defines a recursive function: the model deadlocks at x = 1 as in
\* PrimedEnabled; manyan-sem proof does not cover it, as no recursion is in the fragment of ENABLED.
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
Init == x = 0
Next == x' = x + 1 /\ (ENABLED A)'
====
