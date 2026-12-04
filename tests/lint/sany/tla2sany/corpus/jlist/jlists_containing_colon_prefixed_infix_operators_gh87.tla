\* SANY: test/tla2sany/corpus/jlist.txt, "Jlists Containing Colon-Prefixed Infix Operators (GH87)"

---- MODULE jlists_containing_colon_prefixed_infix_operators_gh87 ----
conj ==
  /\ lbl :: A
  /\ B := C
  /\ D ::= E

disj ==
  \/ lbl :: A
  \/ B := C
  \/ D ::= E
====

