---- MODULE bag_difference_second_not_bag ----
\* Bags' (-) on a number second: TLC's error names the argument.
EXTENDS Integers, Bags
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == EmptyBag (-) x = EmptyBag
====
INIT Init
NEXT Next
INVARIANT Inv
