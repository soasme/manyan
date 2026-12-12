---- MODULE QuantEnabled ----
\* ENABLED under \A and \E: a process steps until its counter is 2, so
\* some process can step until all are done.
EXTENDS Naturals
CONSTANT Procs
VARIABLE pc
Step(p) == pc[p] < 2 /\ pc' = [pc EXCEPT ![p] = pc[p] + 1]
Init == pc = [p \in Procs |-> 0]
Next == \E p \in Procs : Step(p)
Inv == \A p \in Procs : ENABLED Step(p) \/ pc[p] = 2
Some == (\E p \in Procs : ENABLED Step(p)) \/ \A p \in Procs : pc[p] = 2
====
