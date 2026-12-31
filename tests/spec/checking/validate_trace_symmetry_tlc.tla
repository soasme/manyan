---- MODULE validate_trace_symmetry_tlc ----
\* -validateTrace under SYMMETRY keeps one state of each orbit, so a
\* line that names the other is rejected, as by a trace spec in TLC.
\* options: -validateTrace trace.ndjson
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES who, n
Init == who \in P /\ n = 0
Next == n = 0 /\ n' = 1 /\ who' = who
Sym == Permutations(P)
====
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
SYMMETRY Sym
