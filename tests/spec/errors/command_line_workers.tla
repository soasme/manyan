---- MODULE command_line_workers ----
\* (#1278) No worker: refused as TLC does, exit 1.
\* options: -workers 0
VARIABLE x
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
