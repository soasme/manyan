\* After a violation in an initial state TLC reports a postcondition it cannot use, then the violation again (exit 151).
---- MODULE postcondition_arguments_initial ----
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x = 1
Post(a) == a
====
INIT Init
NEXT Next
POSTCONDITION Post
INVARIANT Inv
