\* options: -workers 1 -continue
---- MODULE alias_view_error_symmetry_continue ----
\* With -continue, the error again is a plain line, as without SYMMETRY.
EXTENDS Integers, TLC
CONSTANT S
VARIABLES x, z
Init == x = 0 /\ z \in S
Next == x < 3 /\ x' = x + 1 /\ z' \in S \ {z}
Al == [n |-> x]
V == <<IF x = 2 THEN 1 \div 0 ELSE x, z>>
Sym == Permutations(S)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANT S = {s1, s2}
SYMMETRY Sym
ALIAS Al
VIEW V
