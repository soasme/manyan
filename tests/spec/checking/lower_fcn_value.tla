---- MODULE lower_fcn_value ----
\* A function of functions of sequences, as MCLamportMutex's network: an EXCEPT
\* clause sets a row to [r \in Procs |-> ...] built by an operator, each slot the
\* sequence itself, with a message appended or its head taken off, as Broadcast
\* does; and another sets a row to the whole of a row (specs/seq-layout).
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLE net
Procs == 1 .. 2
Send(s, m) == [r \in Procs |-> IF r = s THEN net[s][r] ELSE Append(net[s][r], m)]
Drain(s) == [r \in Procs |-> IF r = s THEN net[s][r] ELSE Tail(net[s][r])]
Init == net = [p \in Procs |-> [q \in Procs |-> <<>>]]
Next == \/ \E s \in Procs, m \in {1, 2} : (\A r \in Procs : Len(net[s][r]) < 3) /\ net' = [net EXCEPT ![s] = Send(s, m)]
        \/ \E s \in Procs : (\A r \in Procs \ {s} : net[s][r] # <<>>) /\ net' = [net EXCEPT ![s] = Drain(s)]
        \/ \E s \in Procs : net' = [net EXCEPT ![s] = net[3 - s]]
TypeOK == net \in [Procs -> [Procs -> Seq({1, 2})]]
====

INIT Init
NEXT Next
INVARIANT TypeOK
