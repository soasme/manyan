---- MODULE symmetry_liveness_log ----
\* Liveness under SYMMETRY, of a log of records: what it costs a state to be told from its permutations.
EXTENDS Naturals, Sequences, TLC
CONSTANTS Proc, Bound
VARIABLES log, seen
Init == log = <<>> /\ seen = [p \in Proc |-> 0]
Write(p) == /\ Len(log) < Bound
            /\ log' = Append(log, [by |-> p, kind |-> IF seen[p] = 0 THEN "first" ELSE "again"])
            /\ seen' = [seen EXCEPT ![p] = seen[p] + 1]
Next == (\E p \in Proc : Write(p)) \/ UNCHANGED <<log, seen>>
Spec == Init /\ [][Next]_<<log, seen>> /\ WF_<<log, seen>>(Next)
Sym == Permutations(Proc)
Full == <>(Len(log) = Bound)
====
SPECIFICATION Spec
CONSTANTS Proc = {a, b, c}
          Bound = 10
SYMMETRY Sym
PROPERTY Full
