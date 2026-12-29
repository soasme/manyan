---- MODULE LocalDiamond ----
\* LocalDiamondP is reached twice, once through a LOCAL INSTANCE in
\* LocalDiamondS (hidden) and once by extension in LocalDiamondQ (seen):
\* each name means one thing.
EXTENDS LocalDiamondS, LocalDiamondQ
VARIABLE x
Init == x = Zero
Next == x' = x
Inv == Fact /\ Twice(x) = 2
====
