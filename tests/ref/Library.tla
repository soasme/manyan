---- MODULE Library ----
\* Randomization is a library module the reference does not have: what
\* it means is not open, only unknown to the reference.
INSTANCE Randomization
VARIABLE x
Init == x = 0
Next == x' = x
====
