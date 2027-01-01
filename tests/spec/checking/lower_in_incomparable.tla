---- MODULE lower_in_incomparable ----
\* "a" \in s: FALSE while s is {}, then an error, a string compared with
\* an integer, as TLC: the engine's, the universe's elements of another kind.
EXTENDS Naturals
VARIABLE s
Init == s = {}
Next == /\ ~("a" \in s)
        /\ \E i \in 1 .. 3 : i \notin s /\ s' = s \cup {i}
TypeOK == s \subseteq 1 .. 3
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
