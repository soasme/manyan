---- MODULE lower_bool_eq ----
\* -comp lowers f[i] = TRUE, an atom of Booleans against a Boolean, and
\* (n = 0) = (f[i] = FALSE), two Booleans: no action is the engine's.
EXTENDS Naturals
VARIABLES f, n
Init == f = [i \in 1 .. 3 |-> FALSE] /\ n = 0
Next == \E i \in 1 .. 3 : \/ f[i] = FALSE /\ f' = [f EXCEPT ![i] = TRUE] /\ n' = (n + 1) % 4
                          \/ f[i] = TRUE /\ (n = 0) = (f[i] = FALSE) /\ f' = f /\ n' = n
                          \/ f[i] = TRUE /\ f' = [f EXCEPT ![i] = FALSE] /\ n' = n
TypeOK == f \in [1 .. 3 -> BOOLEAN] /\ n \in 0 .. 3
====

INIT Init
NEXT Next
INVARIANT TypeOK
