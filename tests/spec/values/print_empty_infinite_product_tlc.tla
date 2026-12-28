---- MODULE print_empty_infinite_product_tlc ----
\* As TLC without -strict: an empty product with an infinite part before the
\* empty one compares and counts, but printing it sizes the infinite part.
\* (soasme/manyan#428)
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT({} \X Int)
ASSUME PrintT(<<Cardinality(Int \X {}), (Int \X {}) = {}>>)
ASSUME PrintT(<<Int \X {}>>)
====
