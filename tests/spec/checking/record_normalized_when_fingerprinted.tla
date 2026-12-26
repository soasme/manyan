---- MODULE record_normalized_when_fingerprinted ----
\* A state TLC fingerprinted has its records' fields in order: ToString
\* shows them so. (#863)
EXTENDS TLC
VARIABLE rec
ASSUME PrintT(ToString([nib |-> "", tip |-> ""]))
Boot == rec = [tip |-> TRUE, nib |-> "m"]
Hold == UNCHANGED rec
Show == PrintT(ToString(rec))
====
INIT Boot
NEXT Hold
INVARIANT Show
