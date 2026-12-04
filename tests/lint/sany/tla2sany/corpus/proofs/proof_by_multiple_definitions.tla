\* SANY: test/tla2sany/corpus/proofs.txt, "Proof by Multiple Definitions"

---- MODULE proof_by_multiple_definitions ----
LEMMA TRUE
PROOF BY ONLY
  P,
  Q
  DEFS
    >,
    R,
    =
====

