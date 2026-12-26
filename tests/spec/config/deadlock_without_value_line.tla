---- MODULE deadlock_without_value_line ----
\* A keyword with no value at the end of the file: TLC names its line, not
\* the file's last (#957).
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
CHECK_DEADLOCK


