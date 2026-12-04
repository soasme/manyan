\* SANY: test/tla2sany/corpus/proofs.txt, "Invalid Use of LOCAL in Proof"

---- MODULE LocalInDefStep ----
THEOREM TRUE
PROOF
    <1> DEFINE LOCAL x == 4
    <1> QED
====

