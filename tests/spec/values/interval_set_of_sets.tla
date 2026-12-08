---- MODULE interval_set_of_sets ----
\* (tlc-006) A set of two intervals, one huge: they compare as intervals,
\* without enumerating either.
EXTENDS Integers
ASSUME {1 .. 479001600, 1 .. 5} # {}
====
