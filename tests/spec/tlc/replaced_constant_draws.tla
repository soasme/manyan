\* options: -fp 0 -seed 11
---- MODULE replaced_constant_draws ----
\* C <- D with a D that draws: each use of C draws again, as TLC.
EXTENDS Naturals, TLC
CONSTANT Lot
Pick == RandomElement(1000..9999999)
VARIABLE kept
Start == kept = <<Lot, 0>>
Step == kept[2] < 1 /\ kept' = <<kept[1], 1>>
Again == kept[1] = Lot
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
INVARIANT Again
CONSTANT Lot <- Pick
