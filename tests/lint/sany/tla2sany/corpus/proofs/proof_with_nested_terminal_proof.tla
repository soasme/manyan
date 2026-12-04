\* SANY: test/tla2sany/corpus/proofs.txt, "Proof with Nested Terminal Proof"

---- MODULE proof_with_nested_terminal_proof ----
LEMMA TRUE
PROOF
<*> 1
  <+> 2
  <1> QED
    PROOF BY P
<*> 3
  <+> 4
  <1> QED
    OBVIOUS
<*> 5
  <+> 6
  <1> QED
    PROOF OMITTED
<*> 7
<0> QED
====

