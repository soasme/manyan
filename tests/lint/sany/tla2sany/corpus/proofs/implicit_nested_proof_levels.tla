\* SANY: test/tla2sany/corpus/proofs.txt, "Implicit Nested Proof Levels"

---- MODULE implicit_nested_proof_levels ----
COROLLARY TRUE
<*> 1
  <+> 2
    <+> 3
      <+> 4
      <*> QED
    <*> QED
  <*> 5
    <+> 6
    <*> QED
  <*> QED
<*> 7
<*> QED
====

