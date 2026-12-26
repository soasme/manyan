\* BagIn of an element that does not compare with the bag's: an error, as e \in DOMAIN B is one.
---- MODULE bag_in_other_type ----
EXTENDS Naturals, TLC, Bags
Jar == (1 :> 2) @@ (2 :> 1)
ASSUME PrintT(<<BagIn(1, Jar), BagIn(3, Jar)>>)
ASSUME PrintT(BagIn("one", Jar))
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
