\* SANY: test/tla2sany/corpus/proofs.txt, "Extra QED"

---- MODULE extra_qed ----
THEOREM x == TRUE
<1> P
  <+> Q
  <*> QED
  <*> QED
<1> QED
====

