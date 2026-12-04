\* SANY: test/tla2sany/corpus/proofs.txt, "Nested Proof"

---- MODULE nested_proof ----
THEOREM TRUE
PROOF
<*> 1
<0> 2
  <+> 3
  <1> 4
  <*> QED
<0> 5
<*> 6
<0> QED
====

