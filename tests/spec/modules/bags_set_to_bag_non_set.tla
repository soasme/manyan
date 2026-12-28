---- MODULE bags_set_to_bag_non_set ----
\* SetToBag of a value that is no set.
EXTENDS Bags, TLC
VARIABLE sack
Init == sack = "empty"
Next == UNCHANGED sack
ASSUME PrintT(SetToBag("pebble"))
====
INIT Init
NEXT Next
