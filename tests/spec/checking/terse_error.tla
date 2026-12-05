---- MODULE terse_error ----
\* -terse: an error's message prints a set it compares in full, as TLC
\* compares it so; the trace keeps it as written.
\* options: -terse
EXTENDS Naturals, TLC
VARIABLE h
Init == h = [x \in 1..2 |-> x * 10]
Next == h' = [h EXCEPT ![1] = SUBSET {1, 2}] /\ (h[1] = 10 \/ h[3] = 1)
====
INIT Init
NEXT Next
