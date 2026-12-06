---- MODULE print_count_infinite ----
\* PrintT counts the parts of [S -> T] it would print as written: the
\* domain Nat cannot be counted, though the set is empty.
EXTENDS Naturals, TLC
ASSUME PrintT([Nat -> {}])
====
