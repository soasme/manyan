---- MODULE lower_infer ----
\* No invariant gives x or r a set: -comp infers each one's from the
\* states found (specs/layout-infer). Under the tests, which wait for the
\* build, that is the initial states alone. Back's successor is inside
\* the sets, so it packs and its state runs lowered code; Up's leaves
\* them, so the engine stores and expands it, and the trace mixes states
\* packed and not.
EXTENDS Integers, FiniteSets
VARIABLES x, r
Init == x \in 0 .. 1 /\ r = [n |-> x, s |-> {}]
Up == x < 4 /\ x' = x + 1 /\ r' = [n |-> x', s |-> r.s \cup {x}]
Back == x = 1 /\ x' = 0 /\ r' = r
Next == Up \/ Back
Small == Cardinality(r.s) < 3
====
INIT Init
NEXT Next
INVARIANT Small
