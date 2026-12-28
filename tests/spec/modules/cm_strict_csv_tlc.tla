---- MODULE cm_strict_csv_tlc ----
\* options: -allow-io
\* TLC's override, kept without -strict (#1270).
EXTENDS CSV, TLC
ASSUME PrintT(CSVRead(<<"a">>, ";", "data.csv"))
====
