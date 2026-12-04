\* SANY: test/tla2sany/corpus/proofs.txt, "Proof by Module References"

---- MODULE proof_by_module_references ----
LEMMA TRUE
PROOF BY ONLY
  MODULE Naturals,
  MODULE Integers
  DEFS
    MODULE Reals,
    MODULE Sequences
====

