---- MODULE ReplLog ----
\* Leader-based replicated log: every entry is a record of a term and a value,
\* and a node's log is a sequence of them. Written for this benchmark; not
\* taken from another source.
EXTENDS Naturals, Sequences
CONSTANTS Nodes, Values, MaxLen, MaxTerm

VARIABLES log, term, leader
vars == <<log, term, leader>>

Entry == [term : 1..MaxTerm, val : Values]

Init == /\ log = [n \in Nodes |-> <<>>]
        /\ term = [n \in Nodes |-> 1]
        /\ leader = [n \in Nodes |-> FALSE]

Elect(n) == /\ \A m \in Nodes : term[m] <= term[n]
            /\ term[n] < MaxTerm
            /\ term' = [m \in Nodes |-> IF m = n THEN term[n] + 1 ELSE term[m]]
            /\ leader' = [m \in Nodes |-> m = n]
            /\ UNCHANGED log

Add(n, v) == /\ leader[n] /\ Len(log[n]) < MaxLen
                /\ log' = [log EXCEPT ![n] = Append(@, [term |-> term[n], val |-> v])]
                /\ UNCHANGED <<term, leader>>

Replicate(n, m) ==
  /\ n # m /\ leader[n]
  /\ Len(log[m]) < Len(log[n])
  /\ log' = [log EXCEPT ![m] = Append(@, log[n][Len(@) + 1])]
  /\ term' = [term EXCEPT ![m] = IF term[m] < term[n] THEN term[n] ELSE @]
  /\ UNCHANGED leader

Next == \/ \E n \in Nodes : Elect(n)
        \/ \E n \in Nodes, v \in Values : Add(n, v)
        \/ \E n, m \in Nodes : Replicate(n, m)

Spec == Init /\ [][Next]_vars

TypeOK == \A n \in Nodes : \A i \in 1..Len(log[n]) : log[n][i] \in Entry
Prefix == \A n, m \in Nodes : \A i \in 1..Len(log[n]) :
            (i <= Len(log[m]) /\ log[n][i].term = log[m][i].term) => log[n][i] = log[m][i]
Terms == \A n \in Nodes : \A i \in 1..Len(log[n]) : log[n][i].term <= term[n]
Bounded == \A n \in Nodes : \A i \in 1..Len(log[n]) : log[n][i].term >= 1 /\ log[n][i].val \in Values
====
