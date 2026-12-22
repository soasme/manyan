---- MODULE ClashSame ----
EXTENDS ClashOne, ClashAlike
VARIABLE x
Init == x = R
Next == UNCHANGED x
====
