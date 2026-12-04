\* SANY: test/tla2sany/corpus/assume-prove.txt, "Assume/Prove in Suffices Step"

---- MODULE assume_prove_in_suffices_step ----
THEOREM TRUE
<1>a. SUFFICES
  ASSUME CONSTANT x \in S
  PROVE TRUE
<1>b. QED
====

