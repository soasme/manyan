---- MODULE max_set_size_huge_interval ----
\* (tlc-006) A filter of an interval far past the set size bound: its
\* integers are taken in turn, as TLC takes them, and the bound fails once
\* the filter holds too many, without the interval held whole.
EXTENDS Naturals
ASSUME {x \in 1..411248002 : TRUE} # {}
====
