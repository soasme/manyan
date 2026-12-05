---- MODULE max_set_size_default ----
\* TLC builds sets of up to 1000000 elements unless -maxSetSize says.
EXTENDS Naturals
ASSUME {x \in 1..1000000 : TRUE} # {}
ASSUME {x \in 1..1000001 : TRUE} # {}
====
