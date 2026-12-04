\* SANY: test/tla2sany/corpus/unit.txt, "INSTANCE With Jlist Substitutions"

---- MODULE instance_with_jlist_substitutions ----
INSTANCE M WITH
  A <- /\ 1,
  B <- /\ 2,
  C <- /\ \/ 3
          \/ 4,
  D <- \/ 5
====

