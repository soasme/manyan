---- MODULE apalache_assign ----
\* := is =, in Init and in Next, in a disjunction and as a Boolean.
EXTENDS Naturals, Apalache
VARIABLES x, y
Init == x := 0 /\ y := FALSE
Next == \/ x < 3 /\ x' := x + 1 /\ y' := (x = 1)
        \/ x' := 0 /\ y' := TRUE
Inv == x \in 0..3
====
INIT Init
NEXT Next
INVARIANT Inv
