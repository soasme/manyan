---- MODULE pluscal_labels ----
EXTENDS pluscal_labels_base
(* PlusCal options (-label -termination)
--algorithm Count {
variables x = 0;
{ while (x < 3) { x := x + 1; x := x + 2 } }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "0" /\ chksum(tla) = "0")
\* END TRANSLATION
====
