---- MODULE pluscal_assign_undeclared ----
\* As pcal's translator: an assignment to what is no variable of the
\* algorithm is its unrecoverable error, located where pcal is as it reads
\* the assignment: after ||, at the ||. SANY still warns of the algorithm.
\* (make fuzz-lint-oracle seed 1223, from pluscal_labels.)
(* --algorithm A {
variables x = 0;
{ x := 1 || q := 2 } }
*)
\* BEGIN TRANSLATION (chksum(pcal) = "0" /\ chksum(tla) = "0")
\* END TRANSLATION
====
