---- MODULE ksubset_not_set ----
\* TLC's kSubset rejects an S that is no set as it is called (#1160).
EXTENDS Integers, FiniteSetsExt, TLC
ASSUME PrintT(DOMAIN [f |-> kSubset(1, 5)])
====
