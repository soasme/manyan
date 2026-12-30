---- MODULE command_line_max_set_size ----
\* (#1278) A bound below 1: refused as TLC does, exit 1.
\* options: -maxSetSize 0
VARIABLE x
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
