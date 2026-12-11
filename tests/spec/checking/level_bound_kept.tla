---- MODULE level_bound_kept ----
\* Definitions without parameters whose bound name is a variable's: TLC's
\* level bound counts them as of state level, so it evaluates them each
\* time. Seen only where one has an effect: Shown prints at each use;
\* Pure, the same each time, may be computed once.
\* options: -deadlock
EXTENDS Naturals, KeptHelper
VARIABLE x
Init == x = 0
Next == /\ x < 9
        /\ Shown
        /\ x' = CHOOSE y \in Pure : y > x
====
INIT Init
NEXT Next
