---- MODULE fingerprint_init_lazy_choose ----
\* (tlc-001) A CHOOSE without a witness in one of two lazy functions over
\* SUBSET {1}: sorting the set fails, and so does printing it.
\* options: -deadlock
VARIABLE x
Init == x = {[e \in SUBSET {1} |-> CHOOSE c \in {} : TRUE],
             [e \in SUBSET {1} |-> 1]}
Next == UNCHANGED x
====
INIT Init
NEXT Next
