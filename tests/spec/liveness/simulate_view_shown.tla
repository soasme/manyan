\* options: -strict -view -simulate num=3 -seed 5 -depth 6
\* semantics: TLC's graph of a behavior merges the states a VIEW makes one, and
\* its counterexample here is x = 0 forever, which satisfies Lt.
---- MODULE simulate_view_shown ----
\* With -strict, -view still shows the states by the VIEW.
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' = x + 1
D == x' = x + 10
Next == A \/ D
V == x % 3
Lt == (x = 1) ~> (x = 1000)
====
INIT Init
NEXT Next
VIEW V
PROPERTY Lt
