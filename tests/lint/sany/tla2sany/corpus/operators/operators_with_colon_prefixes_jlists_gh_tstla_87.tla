\* SANY: test/tla2sany/corpus/operators.txt, "Operators with Colon Prefixes & Jlists (GH TSTLA #87)"

---- MODULE operators_with_colon_prefixes_jlists_gh_tstla_87 ----
op ==
  /\ A :> B
  /\ A := B
  /\ A ::= B
  /\ A :: B
  /\ A
====

