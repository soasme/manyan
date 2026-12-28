\* options: -strict -simulate num=2 -seed 5 -depth 6
\* semantics: TLC's graph of a behavior merges symmetric states, and its
\* counterexample here leaves out the step to x = b.
---- MODULE simulate_symmetry ----
\* With -strict SYMMETRY merges no states of a simulated behavior (#1207).
EXTENDS TLC
CONSTANT S
VARIABLE x
Sym == Permutations(S)
Init == x \in S
Next == x' \in S \ {x}
Lt == \A s \in S : (x = s) ~> (x # x)
====
CONSTANT S = {a, b}
INIT Init
NEXT Next
SYMMETRY Sym
PROPERTY Lt
