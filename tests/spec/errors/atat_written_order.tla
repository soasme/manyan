\* An error prints a function @@ made as written, not sorted: TLC has not
\* normalized it (#1516).
---- MODULE atat_written_order ----
EXTENDS TLC
ASSUME PrintT(("z" :> 2 @@ "a" :> 3).b)
====
