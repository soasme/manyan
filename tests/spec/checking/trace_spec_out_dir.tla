---- MODULE trace_spec_out_dir ----
\* -teSpecOutDir DIR writes the trace spec in DIR, which TLC makes. The
\* behavior to an error evaluating the next-state relation is replayed
\* too; its last state is the one the error was in.
\* options: -generateSpecTE -teSpecOutDir specs
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ x \in "two")
====
INIT Init
NEXT Next
