---- MODULE InstFair ----
\* WF_ in an instantiated module, read as its definition so that its
\* ENABLED renames as §17.8 has it.
\* open:
I == INSTANCE InstFairN WITH v <- 0
THEOREM Goal == I!Fair => I!Fair
OBVIOUS
====
