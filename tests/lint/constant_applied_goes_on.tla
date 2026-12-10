---- MODULE constant_applied_goes_on ----
\* A built-in constant applied is an error of its resolution, in order: an
\* unknown name before it is reported first, and SANY goes on, the
\* arguments unresolved. (make fuzz-lint-oracle seed 1213, from junctions.)
B == C
C == 1
P == TRUE(Unknown, 3)
Q == STRING (1)
R == D
====
