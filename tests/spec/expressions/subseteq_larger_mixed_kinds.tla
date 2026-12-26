---- MODULE subseteq_larger_mixed_kinds ----
\* A set larger than one of another kind is compared with it all the same,
\* an error, not FALSE. (#832)
EXTENDS Integers
VARIABLE held
Boot == held = {}
Fill == held' = {1}
Outside == ~({"x", "y"} \subseteq held)
====
INIT Boot
NEXT Fill
INVARIANT Outside
CHECK_DEADLOCK FALSE
