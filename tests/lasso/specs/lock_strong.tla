---- MODULE lock_strong ----
EXTENDS Naturals
\* 2816 states: nine processes and one lock; strong fairness gets process 1 the lock.
VARIABLE pc
P == 1..9
Init == pc = [p \in P |-> "idle"]
Ask(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "wait"]
Enter(p) == pc[p] = "wait" /\ (\A q \in P : pc[q] # "cs") /\ pc' = [pc EXCEPT ![p] = "cs"]
Exit(p) == pc[p] = "cs" /\ pc' = [pc EXCEPT ![p] = "idle"]
Next == \E p \in P : Ask(p) \/ Enter(p) \/ Exit(p)
Fair == WF_pc(\E p \in P : Enter(p)) /\ WF_pc(\E p \in P : Exit(p))
Spec == Init /\ [][Next]_pc /\ Fair /\ SF_pc(Enter(1))
First == (pc[1] = "wait") ~> (pc[1] = "cs")
Some == (\E p \in P : pc[p] = "wait") ~> (\E p \in P : pc[p] = "cs")
Free == []<>(\A p \in P : pc[p] # "cs")
====
SPECIFICATION Spec
PROPERTY First
PROPERTY Some
PROPERTY Free
