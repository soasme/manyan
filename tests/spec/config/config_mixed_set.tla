---- MODULE config_mixed_set ----
\* A configuration set whose elements cannot be compared.
EXTENDS TLC
CONSTANT Bag
ASSUME PrintT(Bag)
====
CONSTANT Bag = {"north", FALSE}
