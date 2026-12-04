\* SANY: test/tla2sany/corpus/case.txt, "Conjunct Inside Ambiguous Case (GH tlaplus/tlaplus #487)"

---- MODULE conjunct_inside_ambiguous_case_gh_tlaplus_tlaplus_487 ----
op ==
  CASE A ->
    /\ CASE B -> C
       [] D -> E
  [] F -> G

op2 ==
  CASE H ->
    /\ CASE I -> J
       [] OTHER -> K
  [] L -> M

op3 ==
  CASE N ->
    /\ CASE O -> P
       [] Q -> R
    /\ S
  [] T -> U
====

