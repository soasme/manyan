---- MODULE constraint_overridden_constant ----
\* A definition the configuration gives a value is no literal either (#1031).
VARIABLE x
Cap == 1
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
CONSTANT Cap = 3
ACTION_CONSTRAINT Cap
