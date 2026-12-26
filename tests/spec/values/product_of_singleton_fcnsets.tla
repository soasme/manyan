---- MODULE product_of_singleton_fcnsets ----
\* A product stays unbuilt where a factor's elements cannot be listed, as
\* the one function over a huge domain. (soasme/manyan#410)
EXTENDS Naturals, FiniteSets, TLC
Only(n) == [SUBSET (1..n) -> {"z"}]
ASSUME PrintT(Cardinality(Only(33) \X Only(34)))
ASSUME PrintT(IsFiniteSet(Only(33) \X {1, 2}))
ASSUME PrintT(Cardinality(({1} \X Only(33)) \X {2, 3}))
====
