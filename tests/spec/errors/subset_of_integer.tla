---- MODULE subset_of_integer ----
EXTENDS Naturals
VARIABLE stock
Init == stock = 42
Next == UNCHANGED stock
Choices == \E pick \in SUBSET stock : pick = {}
====
INIT Init
NEXT Next
INVARIANT Choices
