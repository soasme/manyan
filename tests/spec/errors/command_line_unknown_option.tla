---- MODULE command_line_unknown_option ----
\* (#1278) An option TLC does not have: refused as TLC does, exit 1.
\* options: -bogus
VARIABLE x
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
