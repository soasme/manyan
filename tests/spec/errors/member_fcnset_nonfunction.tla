---- MODULE member_fcnset_nonfunction ----
\* TLC names a value not a function as it is, unbroken, and the set of
\* functions as it prints it: written, of 2000 elements or more.
EXTENDS Naturals, TLC
ASSUME (1..7) \X (1..7) \in [1..7 -> 1..7]
====
