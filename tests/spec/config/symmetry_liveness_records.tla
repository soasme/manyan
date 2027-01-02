---- MODULE symmetry_liveness_records ----
\* Liveness under SYMMETRY, of a state of records of strings and numbers: what it costs a state to be told from its permutations.
EXTENDS Naturals, TLC
CONSTANTS Proc, Max
VARIABLE st
Init == st = [p \in Proc |-> [pc |-> "start", n |-> 0]]
Step(p) == /\ st[p].n < Max
           /\ \/ st[p].pc = "start" /\ st' = [st EXCEPT ![p] = [pc |-> "work", n |-> st[p].n + 1]]
              \/ st[p].pc = "work" /\ st' = [st EXCEPT ![p] = [pc |-> "done", n |-> st[p].n + 1]]
              \/ st[p].pc = "done" /\ st' = [st EXCEPT ![p] = [pc |-> "start", n |-> st[p].n + 1]]
Next == (\E p \in Proc : Step(p)) \/ UNCHANGED st
Spec == Init /\ [][Next]_st /\ WF_st(Next)
Sym == Permutations(Proc)
Progress == <>(\A p \in Proc : st[p].n = Max)
====
SPECIFICATION Spec
CONSTANTS Proc = {a, b, c}
          Max = 30
SYMMETRY Sym
PROPERTY Progress
