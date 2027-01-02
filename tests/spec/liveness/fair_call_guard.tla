---- MODULE fair_call_guard ----
\* WF of a call with an argument, guarded by a state predicate (the form of
\* a process's fairness), answered from the steps the search recorded: each
\* process that is at b, where the guard fails, may stay there.
EXTENDS Naturals
CONSTANT Proc
VARIABLE pc
vars == pc
Init == pc = [p \in Proc |-> "a"]
Go(p) == pc[p] = "a" /\ pc' = [pc EXCEPT ![p] = "b"]
Done(p) == pc[p] = "b" /\ pc' = [pc EXCEPT ![p] = "c"]
P(p) == Go(p) \/ Done(p)
Next == \E p \in Proc : P(p)
Spec == Init /\ [][Next]_vars /\ \A p \in Proc : WF_vars(pc[p] = "a" /\ P(p))
Leaves == \A p \in Proc : <>(pc[p] = "c")
====
CONSTANTS Proc = {p1, p2}
SPECIFICATION Spec
PROPERTY Leaves
CHECK_DEADLOCK FALSE
