---- MODULE Shelf ----
EXTENDS Naturals
CONSTANT Height
Books == {b \in (4..6) \X {TRUE} : b[1] <= Height}
====
