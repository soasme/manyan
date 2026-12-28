---- MODULE cm_strict_csv ----
\* semantics: CSVRead by its definition, TRUE (#1270).
\* options: -strict
EXTENDS CSV, TLC
ASSUME PrintT(CSVRead(<<"a">>, ";", "data.csv"))
====
