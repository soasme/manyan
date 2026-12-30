---- MODULE constraint_unfingerprinted_liveness ----
(* A constraint fails on a value TLC cannot fingerprint, and a fairness action
   fails as the state is added to the temporal checks: TLC reports the latter's
   stack, and exits 255 (#1848). *)
EXTENDS Integers, TLC
VARIABLES x
Init == x = 2
Next == x' = 1
AConstr == <<>>[1] = 1
Spec == Init /\ [][Next]_x /\ WF_x(Next /\ CHOOSE j \in {} : TRUE)
P == <>(x = 1)
====
SPECIFICATION Spec
ACTION_CONSTRAINT AConstr
PROPERTY P
