---- MODULE instance_declared_param ----
\* Nor does an instance with parameters: I(3)!Max names nothing.
VARIABLE b
I(m) == INSTANCE Tick WITH Max <- m, c <- b
Init == I(3)!Init /\ I(3)!Max = 3
====
