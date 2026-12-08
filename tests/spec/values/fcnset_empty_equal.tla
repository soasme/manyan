---- MODULE fcnset_empty_equal ----
\* (tlc-022) Sets of functions with an empty domain, or an empty co-domain
\* and a domain that is not, are equal whatever the other set is.
EXTENDS TLC
ASSUME PrintT(<<[{} -> {1}] = [{} -> {2}], [{1} -> {}] = [{2} -> {}]>>)
ASSUME PrintT([{1} -> {}] \subseteq [{2} -> {}] /\ [{2} -> {}] \subseteq [{1} -> {}])
====
