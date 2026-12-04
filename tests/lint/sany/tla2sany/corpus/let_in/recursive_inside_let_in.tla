\* SANY: test/tla2sany/corpus/let_in.txt, "RECURSIVE inside LET/IN"

---- MODULE recursive_inside_let_in ----
op ==
  LET
    RECURSIVE f(_)
    f(n) == IF n =< 0 THEN 1 ELSE n * f(n-1)
  IN f(5)
====

