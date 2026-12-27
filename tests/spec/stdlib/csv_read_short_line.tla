---- MODULE csv_read_short_line ----
\* options: -allow-io
\* CSVRead of a line with fewer fields than columns: an error inside the
\* operator, after it has collected fields and records. Under the sanitizers
\* what it held must not be lost (#1315).
EXTENDS CSV, TLC
ASSUME PrintT(CSVRead(<<"one", "two">>, "#", "in.csv"))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
