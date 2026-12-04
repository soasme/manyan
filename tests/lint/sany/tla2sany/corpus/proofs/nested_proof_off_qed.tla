\* SANY: test/tla2sany/corpus/proofs.txt, "Nested Proof Off QED"

---- MODULE nested_proof_off_qed ----
PROPOSITION TRUE
PROOF
<*> 1
  PROOF
  <+> 2
  <1> QED
    PROOF
    <*> 3
      <1000> 4
      <*> QED
    <2> QED
<0> QED
====

