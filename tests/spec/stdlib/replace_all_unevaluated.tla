---- MODULE replace_all_unevaluated ----
\* ReplaceAllSubSeqs with s = t gives r back, its entries unevaluated (#825).
EXTENDS Naturals, TLC, SequencesExt
ASSUME PrintT(ReplaceAllSubSeqs([k \in 1..2 |-> IF k = 1 THEN 7 ELSE 1 \div 0], <<9>>, <<9>>)[1])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
