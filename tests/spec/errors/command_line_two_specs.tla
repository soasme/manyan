---- MODULE command_line_two_specs ----
\* (#1278) A second input file, which was checked in the first's place: refused as TLC does, exit 1.
\* options: Other
VARIABLE x
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
