---- MODULE OpenHolds ----
\* F -+-> G where G holds of the specification (a fair behavior of it satisfies G), whatever F is.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 2 /\ x' = 2
Spec == Init /\ [][Next]_x /\ WF_x(x \in {0, 1} /\ x' = x + 1)
\* F is no state predicate, []P or [][A]_v; G is a safety property
Safety == <>(x = 5) -+-> [](x < 9)
\* G is a liveness property: only fair behaviors satisfy it
Liveness == [](x < 9) -+-> <>(x = 2)
\* F is of the fragment, G holds on fair behaviors only
Fairly == [](x < 9) -+-> [](x # 1)
\* G does not hold: a fair behavior takes x to 2
Reaches == <>(x = 5) -+-> [](x # 2)
====
