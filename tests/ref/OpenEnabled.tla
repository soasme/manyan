---- MODULE OpenEnabled ----
\* ENABLED (x' = 1 /\ y' # y) is TRUE: y' = 1 is a witness. Ref, without a
\* universe, takes y' as y where the action leaves it open, finds no
\* witness, and so cannot answer FALSE.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Inv == ENABLED (x' = 1 /\ y' # y)
====
