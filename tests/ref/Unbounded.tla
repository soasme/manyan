---- MODULE Unbounded ----
\* Levels that never end: ref searches as far as the first error, here
\* at depth 21, past its first try of 16 levels.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 20
====
