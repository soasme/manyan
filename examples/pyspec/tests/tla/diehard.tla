---- MODULE diehard ----
EXTENDS Integers
VARIABLES big, small
Init == big = 0 /\ small = 0
FillBig == big' = 5 /\ UNCHANGED small
FillSmall == small' = 3 /\ UNCHANGED big
EmptyBig == big' = 0 /\ UNCHANGED small
EmptySmall == small' = 0 /\ UNCHANGED big
BigToSmall == \/ big + small <= 3 /\ big' = 0 /\ small' = big + small
              \/ big + small > 3 /\ big' = big + small - 3 /\ small' = 3
SmallToBig == \/ big + small <= 5 /\ big' = big + small /\ small' = 0
              \/ big + small > 5 /\ big' = 5 /\ small' = big + small - 5
Next == FillBig \/ FillSmall \/ EmptyBig \/ EmptySmall \/ BigToSmall \/ SmallToBig
NotSolved == big /= 4
====
