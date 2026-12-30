---- MODULE InstStd ----
\* InstStdN's Len is Sequences', not the Len defined here.
EXTENDS Naturals
VARIABLE x
Len(s) == 7
I == INSTANCE InstStdN WITH c <- 1
Init == x = I!F
Next == x' = x
Inv == x = 2
====
