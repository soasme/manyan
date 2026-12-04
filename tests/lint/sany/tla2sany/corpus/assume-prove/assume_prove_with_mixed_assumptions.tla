\* SANY: test/tla2sany/corpus/assume-prove.txt, "Assume/Prove with Mixed Assumptions"

---- MODULE assume_prove_with_mixed_assumptions ----
THEOREM thm ==
  ASSUME
    NEW f,
    1 + 2,
    /\ 1
    /\ 2,
    lbl :: ASSUME P PROVE Q
  PROVE C
OMITTED
====

