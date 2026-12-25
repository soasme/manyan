---- MODULE symmetry_step_kept ----
\* options: -strict
\* semantics: TLC finds no violation: its graph keeps one step of (a :> 0 @@ b :> 1) to its class, the first, which stutters
\* f goes between (a :> 0 @@ b :> 1) and (a :> 1 @@ b :> 0) and never has
\* 1 everywhere, so the ~> fails on a behavior SF_f(Next) allows: both
\* states are kept, as without the symmetry.
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
Init == f = [p \in P |-> 0]
Next == \E p, q \in P : f[p] < 1 /\ f' = [f EXCEPT ![p] = f[p] + 1, ![q] = 0]
Spec == Init /\ [][Next]_f /\ SF_f(Next)
Prop == (\E p \in P : f[p] = 1) ~> (\A p \in P : f[p] = 1)
Sym == Permutations(P)
====
CONSTANT P = {a, b}
SPECIFICATION Spec
PROPERTY Prop
SYMMETRY Sym
