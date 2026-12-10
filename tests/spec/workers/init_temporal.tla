---- MODULE init_temporal ----
\* Init computed by the workers with a temporal property: the search
\* evaluates the property's state predicates on each initial state as it
\* merges them, in order, so the error on one is TLC's, as with one worker.
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..199 /\ y \in 0..49
Next == x' = (x + 1) % 200 /\ UNCHANGED y
Bad == IF x = 120 /\ y = 7 THEN 1 \div 0 = 0 ELSE TRUE
P == Bad /\ []<>(x = 0)
====
INIT Init
NEXT Next
PROPERTY P
