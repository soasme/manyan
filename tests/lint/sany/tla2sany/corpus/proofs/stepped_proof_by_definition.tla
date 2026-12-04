\* SANY: test/tla2sany/corpus/proofs.txt, "Stepped Proof by Definition"

---- MODULE stepped_proof_by_definition ----
PROPOSITION P => Q
PROOF
  <1> P
  <1> Q
    PROOF BY P
  <1> QED
=====================

