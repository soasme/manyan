---- MODULE replaced_constant_prints ----
\* C <- D with a D that prints: it prints at each use of C, the invariant
\* on every state among them.
EXTENDS Naturals, TLC
CONSTANT Lot
Loud == PrintT("used") /\ TRUE
VARIABLE kept
Start == kept = <<Lot, 0>>
Step == kept[2] < 2 /\ kept' = <<kept[1], kept[2] + 1>>
Again == kept[1] = Lot
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
INVARIANT Again
CONSTANT Lot <- Loud
