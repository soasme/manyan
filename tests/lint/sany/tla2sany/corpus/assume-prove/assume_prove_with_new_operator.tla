\* SANY: test/tla2sany/corpus/assume-prove.txt, "Assume/Prove With New Operator"

---- MODULE assume_prove_with_new_operator ----
THEOREM thm ==
  ASSUME NEW TEMPORAL f(_, _)
  PROVE C
OMITTED
====

