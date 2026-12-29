\* options: -workers 1
---- MODULE alias_view_error_symmetry ----
\* TLC prints a successor the VIEW fails on by its ALIAS record, under SYMMETRY too (#1634).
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
