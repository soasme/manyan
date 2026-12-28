---- MODULE csv_read_column_number ----
\* options: -allow-io
\* CSVRead with a column name that is not a string: an error inside the
\* operator, after it has read the file's lines. Under the sanitizers what it
\* held must not be lost (#1315).
EXTENDS CSV, TLC
ASSUME CSVRead(<<1>>, "#", "in.csv") # <<>>
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
