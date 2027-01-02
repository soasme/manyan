---- MODULE constraint_assert_liveness ----
(* A constraint fails an Assert, and a fairness action fails as the state is
   added to the temporal checks: the Assert's status, the latter's stack (#1848). *)
EXTENDS Integers, TLC
VARIABLES x
Init == x = 2
Next == x' = 1
AConstr == Assert(FALSE, "a")
Spec == Init /\ [][Next]_x /\ WF_x(Next /\ CHOOSE j \in {} : TRUE)
P == <>(x = 1)
====
SPECIFICATION Spec
ACTION_CONSTRAINT AConstr
PROPERTY P
