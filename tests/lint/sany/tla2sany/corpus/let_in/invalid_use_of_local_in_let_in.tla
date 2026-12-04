\* SANY: test/tla2sany/corpus/let_in.txt, "Invalid Use of LOCAL in LET/IN"

---- MODULE LocalInLetIn ----
foo == LET LOCAL bar == 5 IN TRUE
====

