---- MODULE invariant_error_siblings_dump ----
\* options: -dump dot states
\* As invariant_error_siblings. -dump writes the siblings TLC's replay of the step finds after the error.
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
