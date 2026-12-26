---- MODULE Kept ----
\* 17.8: an instance that keeps a variable renames it under ENABLED too, so
\* an argument's prime is apart from it; TLC finds Inv FALSE.
EXTENDS Naturals
VARIABLE q
INSTANCE KMid
I == INSTANCE K
Init == q = 0
Next == q' = 1 - q
Inv == Try(q' = 2) /\ I!Try(q' = 2) /\ H
====
