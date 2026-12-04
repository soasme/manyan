\* SANY: test/tla2sany/corpus/jlist.txt, "Invalid parentheses use in jlist"

---- MODULE invalid_parentheses_use_in_jlist ----
op ==
    /\ 1
    /\ (2
)
    /\ 3
====

