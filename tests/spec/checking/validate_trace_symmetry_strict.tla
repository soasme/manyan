---- MODULE validate_trace_symmetry_strict ----
\* semantics: the trace is a behavior; -strict checks it without the
\* SYMMETRY that hides it (#1908).
\* options: -strict -validateTrace trace.ndjson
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
