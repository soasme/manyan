---- MODULE view_symmetry_messages ----
\* With a VIEW and a SYMMETRY of four servers, TLC takes the least of a
\* state's 24 permutations. Manyan permutes only what holds a server, and a
\* value that the states of one expansion share once: rebuilt for each state,
\* the table and the log cost twenty times the search (Raft's messages, in
\* Vanlightly/raft-tlaplus RaftWithReconfigJointConsensus, 70 s of CPU). The
\* test fails by its time.
\* seconds: 15
\* no-coordinator: its coordinator holds about 25 times a one-process run's memory (#2104)
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Procs
VARIABLES table, msgs, seen, log, term
vars == <<table, msgs, seen, log, term>>
Init == /\ table = [i, j \in 1..9 |-> {i, j}]
        /\ msgs = {} /\ seen = {}
        /\ log = [p \in Procs |-> <<>>]
        /\ term = [p \in Procs |-> 0]
Send(p, q) == /\ Cardinality(msgs) < 3
              /\ msgs' = msgs \cup {[from |-> p, to |-> q, term |-> term[p]]}
              /\ seen' = seen \cup {<<term[p], p>>}
              /\ UNCHANGED <<table, log, term>>
Bump(p) == /\ term[p] < 1
           /\ term' = [term EXCEPT ![p] = @ + 1]
           /\ UNCHANGED <<table, msgs, seen, log>>
Extend(p) == /\ Len(log[p]) < 1
             /\ log' = [log EXCEPT ![p] = Append(@, term[p])]
             /\ UNCHANGED <<table, msgs, seen, term>>
Next == \E p \in Procs : Bump(p) \/ Extend(p) \/ \E q \in Procs \ {p} : Send(p, q)
Sym == Permutations(Procs)
====
CONSTANTS Procs = {p1, p2, p3, p4}
INIT Init
NEXT Next
VIEW vars
SYMMETRY Sym
CHECK_DEADLOCK FALSE
