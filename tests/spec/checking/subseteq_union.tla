---- MODULE subseteq_union ----
\* S \subseteq T for T a union, in an action: each element of S sought in
\* T's parts, as TLC keeps T; a model value among them sought by equality.
EXTENDS Naturals
CONSTANT m
VARIABLE r, sent
Init == r = {} /\ sent = {}
Next == \/ \E x \in 1..3 : x \notin sent /\ sent' = sent \cup {x} /\ r' = r
        \/ \E s \in SUBSET (1..4) : /\ s \subseteq (sent \cup {4})
                                     /\ r \subseteq s
                                     /\ r' = s /\ sent' = sent
Inv == {m} \subseteq ({m} \cup {m}) /\ ~(r \subseteq ({2} \cup {3}) /\ 2 \in r /\ 3 \in r)
====
CONSTANT m = m
INIT Init
NEXT Next
INVARIANT Inv
