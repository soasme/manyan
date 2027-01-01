---- MODULE lower_in_outside ----
\* 7 is in no subset of s's universe, 1 .. 3: 7 \in s is FALSE, with no
\* expansion given up to the engine.
\* lowered: none given up
EXTENDS Naturals
VARIABLE s
Init == s = {}
Next == /\ ~(7 \in s)
        /\ \E i \in 1 .. 3 : i \notin s /\ s' = s \cup {i}
TypeOK == s \subseteq 1 .. 3
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
