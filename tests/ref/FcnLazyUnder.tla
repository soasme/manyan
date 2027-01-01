---- MODULE FcnLazyUnder ----
\* FcnLazyLet's calls of a LET operator on a function ref keeps unevaluated, where the call is under a
\* binder (\A, \E, CHOOSE, a set comprehension, a set map), in a record field, in EXCEPT, in CASE or under a nested LET.
EXTENDS Integers
ASSUME LET Same(f) == f = f IN \A n \in {1, 2} : Same([i \in Nat |-> i])
ASSUME LET Same(f) == f = f IN \E n \in {1, 2} : Same([i \in Nat |-> i])
ASSUME LET Same(f) == f = f IN (CHOOSE n \in {1} : Same([i \in Nat |-> i])) = 1
ASSUME LET F(f) == f[3] IN {n \in {1, 2} : F([i \in Nat |-> i]) = 3} = {1, 2}
ASSUME LET F(f) == f[3] IN {F([i \in Nat |-> i]) + n : n \in {1, 2}} = {4, 5}
ASSUME LET F(f) == f[3] IN [a |-> F([i \in Nat |-> i]), b |-> 1].a = 3
ASSUME LET F(f) == f[3] IN [[a |-> 1] EXCEPT !.a = @ + F([i \in Nat |-> i])].a = 4
ASSUME LET F(f) == f[3] IN CASE F([i \in Nat |-> i]) = 3 -> TRUE [] OTHER -> FALSE
ASSUME LET F(f) == f[3] IN CASE 1 = 2 -> FALSE [] OTHER -> F([i \in Nat |-> i]) = 3
ASSUME LET F(f) == f[3] IN LET g == 1 IN F([i \in Nat |-> i]) = 3 /\ g = 1
ASSUME LET F(f) == f[3] IN \A n \in {1, 2} : \E m \in {3} : F([i \in Nat |-> i]) = m /\ n # m
====
