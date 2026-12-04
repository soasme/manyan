\* SANY: test/tla2sany/corpus/at.txt, "@ in an EXCEPT replacement tuple set"

---- MODULE in_an_except_replacement_tuple_set ----

f == <<1>>

op == [f EXCEPT ![1] = {<<@>> \in {<<1>>}}]

====

