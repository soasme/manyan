---- MODULE FcnLazyUnderBad ----
\* FcnLazyUnder's positions, one wrong claim each, in one assumption: it is FALSE only if each is.
EXTENDS Integers
ASSUME (LET Same(f) == f # f IN \A n \in {1, 2} : Same([i \in Nat |-> i]))
  \/ (LET Same(f) == f # f IN \E n \in {1, 2} : Same([i \in Nat |-> i]))
  \/ (LET Same(f) == f = f IN (CHOOSE n \in {1} : Same([i \in Nat |-> i])) = 2)
  \/ (LET F(f) == f[3] IN {n \in {1, 2} : F([i \in Nat |-> i]) = 4} = {1, 2})
  \/ (LET F(f) == f[3] IN {F([i \in Nat |-> i]) + n : n \in {1, 2}} = {3, 5})
  \/ (LET F(f) == f[3] IN [a |-> F([i \in Nat |-> i]), b |-> 1].a = 4)
  \/ (LET F(f) == f[3] IN [[a |-> 1] EXCEPT !.a = @ + F([i \in Nat |-> i])].a = 3)
  \/ (LET F(f) == f[3] IN CASE F([i \in Nat |-> i]) = 4 -> TRUE [] OTHER -> FALSE)
  \/ (LET F(f) == f[3] IN CASE 1 = 2 -> FALSE [] OTHER -> F([i \in Nat |-> i]) = 4)
  \/ (LET F(f) == f[3] IN LET g == 1 IN F([i \in Nat |-> i]) = 3 /\ g = 2)
  \/ (LET F(f) == f[3] IN \A n \in {1, 2} : \E m \in {3} : F([i \in Nat |-> i]) = m /\ n = m)
====
