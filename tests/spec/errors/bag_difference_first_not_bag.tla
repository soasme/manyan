---- MODULE bag_difference_first_not_bag ----
\* Bags' (-) on a number first: TLC's error names the argument.
EXTENDS Integers, Bags
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x (-) EmptyBag = EmptyBag
====
INIT Init
NEXT Next
INVARIANT Inv
