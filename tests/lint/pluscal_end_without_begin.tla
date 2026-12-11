---- MODULE pluscal_end_without_begin ----
EXTENDS pluscal_labels_base
(* PlusCal options (-label -termination)
--algorithm Count {
variables x = 0;
{ while (x < 3) { x := x + 1; DOMAIN := x + 2 } }
} *)
\* An END TRANSLATION without its BEGIN: SANY translates the algorithm, then fails reading a line before the module's first.
\* END TRANSLATION
====
