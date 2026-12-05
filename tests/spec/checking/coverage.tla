---- MODULE coverage ----
\* options: -coverage 1 -fp 0
\* TLC's coverage statistics: each variable's distinct values, Init's and
\* each action's states, and how often each part of them, the invariant and
\* the constraint was evaluated.
EXTENDS Naturals, Sequences
CONSTANT Procs
VARIABLES pc, q, f
vars == <<pc, q, f>>
Guard(p) == pc[p] = "idle"
Send(p) == /\ Guard(p)
           /\ pc' = [pc EXCEPT ![p] = "sent"]
           /\ q' = Append(q, p)
           /\ UNCHANGED f
Recv == /\ q # <<>>
        /\ LET h == Head(q) IN
             /\ q' = Tail(q)
             /\ f' = [f EXCEPT ![h] = @ + 1]
             /\ pc' = [pc EXCEPT ![h] = IF f[h] > 0 THEN "idle" ELSE "done"]
Reset == /\ \A p \in Procs : pc[p] = "done"
         /\ pc' \in [Procs -> {"idle"}]
         /\ UNCHANGED <<q, f>>
Pick == \E p \in Procs : CASE pc[p] = "sent" -> UNCHANGED vars
                           [] OTHER -> FALSE
Init == /\ pc = [p \in Procs |-> "idle"]
        /\ q = <<>>
        /\ f = [p \in Procs |-> 0]
Next == \/ \E p \in Procs : Send(p)
        \/ Recv
        \/ Reset
        \/ Pick
Inv == Len(q) <= 2 /\ \A p \in Procs : f[p] \in 0..3
Bound == \A p \in Procs : f[p] < 3
====
CONSTANT Procs = {1, 2}
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Bound
