---- MODULE model_value_in_built_sets ----
\* A model value is in no set of sequences, functions, records or tuples.
EXTENDS Integers, Sequences, TLC
CONSTANT Empty
VARIABLE slot
Init == slot = Empty
Next == slot' = IF slot = Empty THEN <<"tea">> ELSE Empty
Brewing == slot \in Seq({"tea", "coffee"})
Shape == slot = Empty => ~Brewing
ASSUME PrintT(<<Empty \in Seq(Nat), Empty \in [{1, 2} -> BOOLEAN], Empty \in [hot : {1}],
                Empty \in {1} \X {2}, Empty \notin Seq({1}), <<Empty>> \in Seq(Nat)>>)
====
CONSTANT Empty = Empty
INIT Init
NEXT Next
INVARIANT Shape
