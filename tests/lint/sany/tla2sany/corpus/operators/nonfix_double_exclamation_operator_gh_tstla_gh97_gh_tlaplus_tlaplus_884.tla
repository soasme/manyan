\* SANY: test/tla2sany/corpus/operators.txt, "Nonfix Double Exclamation Operator (GH TSTLA #GH97, GH tlaplus/tlaplus #884)"

---- MODULE nonfix_double_exclamation_operator_gh_tstla_gh97_gh_tlaplus_tlaplus_884 ----
op == A!!!(1,2)
op == A!B!!!(1,2)
op == A!!! !!!(1,2)
op == !! !!! !!! !!! !!!(1,2)
op == A !! B
op ==
  /\ A
  /\ B
  !! C
op ==
  /\ A
  /\ B
   !! C
====

