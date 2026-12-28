---- MODULE order_unknown_substituted ----
\* TLC takes the unknown names left of <- as its Hashtable enumerates them:
\* Aa first, whatever order the file has, here past a rehash.
EXTENDS Naturals
VARIABLE v
Two == 2
Init == v = 0
Next == v < 2 /\ v' = v + 1
Spec == Init /\ [][Next]_v
CFalse == FALSE
Const == TRUE
====
INIT Init
NEXT Next
CONSTANTS
c <- Two
d <- Two
e <- Two
f <- Two
g <- Two
h <- Two
i <- Two
j <- Two
k <- Two
m <- Two
Aa <- Two
Zz <- Two
