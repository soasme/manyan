\* SANY: test/tla2sany/corpus/assume-prove.txt, "Nested Assume/Prove With Label"

---- MODULE nested_assume_prove_with_label ----
THEOREM thm ==
  ASSUME asm :: 
    ASSUME P
    PROVE Q
  PROVE C
OMITTED
====

