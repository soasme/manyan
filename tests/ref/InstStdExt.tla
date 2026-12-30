---- MODULE InstStdExt ----
\* Len is defined by a module this one extends, and used there and here:
\* InstStdN's Len is still Sequences'.
EXTENDS InstStdExtE
VARIABLE x
I == INSTANCE InstStdN WITH c <- 1
Init == x = I!F
Next == x' = x
Inv == x = 2 /\ Mine = 7 /\ Len(<<1, 2, 3>>) = 7
====
