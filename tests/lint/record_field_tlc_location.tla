---- MODULE record_field_tlc_location ----
\* SANY's warning for a record field named as a definition cites where TLC
\* defines it: TLC.tla's lines as the jar's, kept in step with them.
\* (make fuzz-lint-oracle seed 1217, from tlcset_upstream.)
EXTENDS TLC
P == [TLCGet |-> 1, Permutations |-> 2, ToString |-> 3]
====
