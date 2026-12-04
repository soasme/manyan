\* SANY: test/tla2sany/corpus/jlist.txt, "Two Mismatched Jlists"

---- MODULE two_mismatched_jlists ----
opA ==
    /\ 1
    /\ 2
    \/ 3

opB ==
    \/ 1
    \/ 2
    /\ 3
====

