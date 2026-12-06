---- MODULE integers_64_too_big ----
\* options: -integers 64
\* A literal past 2^63 - 1 is still too big.
EXTENDS Integers
Unused == 9223372036854775808
====
