---- MODULE ClashDiffer ----
\* SANY only warns: each module's R is its own, which ref does not keep apart.
EXTENDS ClashOne, ClashTwo
VARIABLE x
Init == x = R
Next == UNCHANGED x
====
