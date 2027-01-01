\* An argument kept with no state to hold for (f decides before it reads x)
\* is still read again where the state being generated has changed, as TLC
\* reads a LazyValue: here it counts 5 states generated, not 6.
---- MODULE let_read_again_on_kept_value ----
EXTENDS Naturals
VARIABLES x, y
Begin == x = 0 /\ y = 0
P(f) ==
    /\ \/ x' = 0 /\ f = TRUE
       \/ x' = 1 /\ f = TRUE /\ f
    /\ y' = 0
Move == \E k \in {1} : P(k = 1 \/ x = 0)
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
