\* A function or filter over an infinite set, of a constant definition, in a
\* variable the VIEW leaves out: the state keeps it, as TLC does (#400).
\* After TLC's Github1487Infinite.
\* no-coordinator: a worker in another process cannot hold a closure (#400)
---- MODULE view_closures_left_out ----
EXTENDS Integers
VARIABLES nat, sub, fcn, def, pred, i, k
f[n \in Nat] == n + 1
Init == /\ nat = Nat
        /\ sub = SUBSET Nat
        /\ fcn = <<[n \in Nat |-> n]>>
        /\ def = f
        /\ pred = {n \in Nat : n > 0}
        /\ i = 0
        /\ k \in 1..8
Next == i < 3 /\ i' = i + 1 /\ UNCHANGED <<nat, sub, fcn, def, pred, k>>
View == <<i, k>>
Inv == /\ 1 \in nat /\ -1 \notin nat
       /\ {0, 1} \in sub /\ {-1} \notin sub
       /\ fcn[1][42] = 42
       /\ def[i] = i + 1
       /\ 1 \in pred /\ 0 \notin pred
====
INIT Init
NEXT Next
VIEW View
INVARIANT Inv
CHECK_DEADLOCK FALSE
