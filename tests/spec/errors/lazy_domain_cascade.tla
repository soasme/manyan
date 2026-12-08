---- MODULE lazy_domain_cascade ----
\* (tlc-performance-002) A function applied outside its domain whose values
\* fail the same way, 8 deep: each is printed as its expression, and the
\* message takes no time exponential in the depth.
EXTENDS Naturals
CONSTANT N
VARIABLE x
RECURSIVE G(_)
G(k) == IF k = 0 THEN [s \in {1} |-> 0][2]
        ELSE [s \in {1, 2, 3} |-> [t \in {1} |-> G(k - 1)]][4]
Init == x = 0
Next == x' = G(N)
====
CONSTANT N = 8
INIT Init
NEXT Next
