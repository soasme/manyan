---- MODULE lower_max_error ----
\* An element that is no number is the engine's: Maximum of {"a"} is its
\* error, with its location and trace, as without -jit (specs/jit-shape).
EXTENDS Integers
VARIABLES s, m
Maximum(S) == LET Max[T \in SUBSET S] ==
                    IF T = {} THEN -1
                    ELSE LET n == CHOOSE n \in T : TRUE
                             r == Max[T \ {n}]
                         IN IF n >= r THEN n ELSE r
              IN Max[S]
Init == s = {} /\ m = -1
Next == \E x \in {2, 5, "a"} : s' = s \cup {x} /\ m' = Maximum(s \cup {x})
TypeOK == s \in SUBSET {2, 5, "a"}
====
INIT Init
NEXT Next
INVARIANT TypeOK
