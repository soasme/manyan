---- MODULE lower_fcn_slots ----
\* g' = [p \in Pos |-> ...] lowers slot by slot, each p a constant: the
\* RECURSIVE Sum over a constant set unrolled (specs/rec-unfold), nb
\* applied at known keys, its CASE as IFs. Pos is an interval: g' is a function TLC
\* prints as a tuple, as the engine's.
EXTENDS Integers
VARIABLE g
Pos == 1 .. 4
RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + Sum(f, S \ {x})
nb[i \in 0 .. 5] == CASE i \notin Pos -> 0 [] g[i] -> 1 [] OTHER -> 0
Init == g = [p \in Pos |-> p = 1]
Next == g' = [p \in Pos |-> Sum(nb, {p - 1, p + 1}) = 1]
TypeOK == g \in [Pos -> BOOLEAN]
Apart == ~(g[2] /\ g[4])
====
INIT Init
NEXT Next
INVARIANTS TypeOK Apart
