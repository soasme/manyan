---- MODULE invariant_error_siblings ----
\* (warpspec-005) An invariant fails to evaluate in the first of a state's
\* successors: TLC has found its siblings too, and counts them distinct and
\* left on the queue.
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' \in {1, 2, 3}
Inv == x = 1 => Head(<<>>) = 1
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
