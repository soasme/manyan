\* SANY: test/tla2sany/corpus/assume-prove.txt, "Assume/Prove With New Constant"

---- MODULE assume_prove_with_new_constant ----
THEOREM thm ==
  ASSUME NEW CONSTANT x \in S
  PROVE C
OBVIOUS
====

