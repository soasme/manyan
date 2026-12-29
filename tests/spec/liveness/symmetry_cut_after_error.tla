---- MODULE symmetry_cut_after_error ----
\* #1639 under SYMMETRY, which makes the successors again as a VIEW does.
EXTENDS Integers, TLC
CONSTANT P
VARIABLE x, p
Init == x = 0 /\ p \in P
Next == \/ x = 0 /\ x' = 1 /\ p' \in P
        \/ x = 0 /\ 1 \in "a" /\ x' = 2 /\ p' = p
Spec == Init /\ [][Next]_<<x, p>>
Prop == TRUE => [](x > 5)
Sym == Permutations(P)
====
SPECIFICATION Spec
PROPERTY Prop
SYMMETRY Sym
CONSTANT P = {a, b}
