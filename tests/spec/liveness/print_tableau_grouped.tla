---- MODULE print_tableau_grouped ----
\* Under fairness, the disjuncts of the negated property share its tableau
\* formula: TLC lumps them into one order of solution and builds one graph
\* for them, where the property's conditions and the steps print again.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE x
Init == x = <<0, 0>>
Step(p) == x[p] = 0 /\ x' = [x EXCEPT ![p] = 1] /\ PrintT(<<"step", p, x>>)
Reset(p) == x[p] = 1 /\ x' = [x EXCEPT ![p] = 0]
Next == \E p \in {1, 2} : Step(p) \/ Reset(p)
Spec == Init /\ [][Next]_x /\ \A p \in {1, 2} : WF_x(Reset(p))
P == \A p \in {1, 2} : (x[p] = 1) ~> (PrintT(<<"Q", p, x>>) /\ x[p] = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
