---- MODULE union_record_tuple ----
\* A record and a non-record function (a tuple, or V_LAMBDA) in a set union
\* compare as functions, as TLC's since 6926ea7: of different lengths, they
\* differ.
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(Cardinality({[x \in 1..1 |-> -3]} \cup {[a |-> 5, b |-> FALSE]}))
====
