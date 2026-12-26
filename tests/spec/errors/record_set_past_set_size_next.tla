---- MODULE record_set_past_set_size_next ----
\* options: -maxSetSize 20
\* Fingerprinting a successor's record set too large to build, TLC names its
\* own exception (#1063).
VARIABLES x
Init == x = 1
Next == x' = [a: {1,2,3}, b: {1,2,3}, c: {1,2,3}]
====
INIT Init
NEXT Next
