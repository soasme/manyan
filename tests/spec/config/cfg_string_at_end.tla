---- MODULE cfg_string_at_end ----
\* A string the file ends in: TLC reads past the last line.
CONSTANT C
VARIABLE x
Init == x = C
Next == x' = x
====
INIT Init
NEXT Next
CONSTANT C = "ab