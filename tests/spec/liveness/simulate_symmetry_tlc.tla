\* options: -simulate num=2 -seed 5 -depth 6
---- MODULE simulate_symmetry_tlc ----
\* SYMMETRY merges a simulated behavior's states, as in TLC (#1207).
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
