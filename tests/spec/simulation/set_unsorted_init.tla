---- MODULE set_unsorted_init ----
\* TLC's simulator normalizes its initial states (deepNormalize), sorting
\* each set: one it cannot sort throws out of it, an unexpected exception.
\* options: -simulate num=2 -depth 3 -seed 1
VARIABLE x
Init == x = {1, "a"}
Next == UNCHANGED x
====
INIT Init
NEXT Next
