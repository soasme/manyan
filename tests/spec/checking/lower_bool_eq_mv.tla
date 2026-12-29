---- MODULE lower_bool_eq_mv ----
\* -comp lowers g[i] = TRUE as Booleans; where g[i] is the model value m,
\* not one, the engine says the two differ, as TLC does.
EXTENDS Naturals
CONSTANT m
VARIABLES f, g
Init == f = [i \in 1 .. 2 |-> FALSE] /\ g = [i \in 1 .. 2 |-> TRUE]
Next == \E i \in 1 .. 2 : \/ f[i] = FALSE /\ f' = [f EXCEPT ![i] = TRUE] /\ g' = g
                          \/ f[i] = TRUE /\ g[i] = TRUE /\ g' = [g EXCEPT ![i] = m] /\ f' = f
                          \/ g[i] # TRUE /\ f[i] = TRUE /\ f' = [f EXCEPT ![i] = FALSE] /\ g' = g
TypeOK == f \in [1 .. 2 -> BOOLEAN] /\ g \in [1 .. 2 -> {TRUE, m}]
====

CONSTANT m = m
INIT Init
NEXT Next
INVARIANT TypeOK
