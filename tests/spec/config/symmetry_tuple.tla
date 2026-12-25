---- MODULE symmetry_tuple ----
\* TLC takes neither a tuple nor a record for a function of SYMMETRY.
\* (soasme/manyan#524)
EXTENDS TLC
CONSTANT P
VARIABLE x
Init == x \in P
Next == UNCHANGED x
Sym == Permutations(P) \cup {<<1>>}
====
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
SYMMETRY Sym
