---- MODULE instance_declared ----
\* An instance gives its definitions, not its constants and variables:
\* I!c names nothing, though c is substituted.
VARIABLE b
I == INSTANCE Tick WITH Max <- 3, c <- b
Init == I!Init /\ I!c = 0
====
