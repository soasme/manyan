\* SANY: test/tla2sany/corpus/at.txt, "@ in an EXCEPT replacement set"

---- MODULE in_an_except_replacement_set ----

f == <<1>>

op == [f EXCEPT ![1] = {@ \in {1}}]

====

