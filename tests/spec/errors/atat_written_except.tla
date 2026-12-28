\* EXCEPT compares its key with a function @@ made in the order written,
\* which says what fails to compare (#1516).
---- MODULE atat_written_except ----
EXTENDS TLC
ASSUME PrintT([("z" :> 2 @@ "a" :> 3) EXCEPT ![0] = @])
====
