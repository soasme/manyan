---- MODULE equality_record_tuple ----
\* A record and a function TLC does not make a record of compare as
\* functions (TLC 6926ea7): of different lengths or keys, they differ.
EXTENDS FiniteSets, TLC
ASSUME PrintT([a |-> 1] = <<1, 2>>)
ASSUME PrintT([a |-> 1] # <<>>)
ASSUME PrintT([n1 : {"a"}] # ({"a"} \X {"a"}))
ASSUME PrintT(Cardinality({<<1, 2>>, [a |-> 1]}))
ASSUME PrintT(Cardinality({[a |-> 1], <<1, 2>>}))
ASSUME PrintT([a |-> 1] \in {<<1, 2>>, <<3, 4>>})
ASSUME PrintT(<<1, 2>> \in {[a |-> 1], [a |-> 2]})
ASSUME PrintT({[a |-> 1], [x \in {1, 2} |-> 1]})
ASSUME PrintT({<<1, 2>>} \cup {[a |-> 1]})
====
