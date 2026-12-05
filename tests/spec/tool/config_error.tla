---- MODULE config_error ----
\* options: -tool
\* A configuration TLC cannot read, which it reads before SANY starts.
VARIABLE x
Init == x = 0
Next == x' = x
====
INIT Init
INIT Init
NEXT Next
