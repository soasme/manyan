---- MODULE model_member ----
\* Model values as members, of sets of model values, and of a set with a
\* number: the set grows by one at a time, until it holds a and c, not b.
EXTENDS Naturals
CONSTANTS a, b, c
VARIABLES s
Init == s = {}
Next == \E m \in {a, b, c} : m \notin s /\ s' = s \cup {m}
Inv == /\ ~(a \in s /\ c \in s /\ b \notin s)
       /\ b \in s \cup {1} => b \in s
       /\ 1 \in s \cup {1}
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANTS a = a b = b c = c
