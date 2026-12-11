---- MODULE pluscal_parse_error ----
\* As SANY: where the translator fails to parse the algorithm, its error,
\* then the algorithm changed, its checksum an empty one's, Java's object's
\* (pcal.Validator). (make fuzz-lint-oracle seed 1244, from pluscal_labels.)
EXTENDS Naturals, TLC
(*
--algorithm Count
variables x = 0;
{ while (x < 3) { x := x + 1 } }
*)
\* BEGIN TRANSLATION (chksum(pcal) = "0" /\ chksum(tla) = "0")
\* END TRANSLATION
====
