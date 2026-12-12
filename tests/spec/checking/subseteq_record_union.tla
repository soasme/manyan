---- MODULE subseteq_record_union ----
\* Messages sent several at once, checked a subset of a union of record
\* sets, until one is not; each process's step guarded by its label.
EXTENDS Naturals
CONSTANT Procs
VARIABLES pc, msgs
Ask == [type : {"ask"}, from : Procs]
Tell == [type : {"tell"}, to : Procs, n : 0..2]
Message == Ask \cup Tell
Init == pc = [p \in Procs |-> "send"] /\ msgs = {}
Send(p) == pc[p] = "send" /\ pc' = [pc EXCEPT ![p] = "tell"]
           /\ msgs' = msgs \cup {[type |-> "ask", from |-> p], [type |-> "tell", to |-> p, n |-> 0]}
Tell1(p) == pc[p] = "tell" /\ pc' = [pc EXCEPT ![p] = "done"]
            /\ msgs' = msgs \cup {[type |-> "tell", to |-> q, n |-> p] : q \in Procs}
Next == \E p \in Procs : Send(p) \/ Tell1(p)
TypeOK == msgs \subseteq Message
====
CONSTANT Procs = {1, 2, 3}
INIT Init
NEXT Next
INVARIANT TypeOK
