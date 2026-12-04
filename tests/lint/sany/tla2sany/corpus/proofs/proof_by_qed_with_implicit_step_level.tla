\* SANY: test/tla2sany/corpus/proofs.txt, "Proof by QED with implicit step level"

---- MODULE proof_by_qed_with_implicit_step_level ----
THEOREM TRUE
PROOF
  <1>a TRUE
  <1>b QED BY <*>a
====

