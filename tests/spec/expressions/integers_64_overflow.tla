---- MODULE integers_64_overflow ----
\* options: -integers 64
\* Past 64 bits is TLC's overflow error, at the new bound.
EXTENDS Integers
ASSUME 9223372036854775807 + 1 > 0
====
