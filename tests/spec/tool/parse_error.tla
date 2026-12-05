---- MODULE parse_error ----
\* options: -tool
\* A spec SANY cannot read: its errors between SANY's start and finish.
VARIABLE x
Init == x = y
Next == x' = x
====
INIT Init
NEXT Next
