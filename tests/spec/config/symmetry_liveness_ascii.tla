---- MODULE symmetry_liveness_ascii ----
\* Liveness under SYMMETRY: the states a permutation makes of one another are told apart by their keys, the values' hashes, or, where TLC's fingerprint takes two strings for one, that fingerprint.
EXTENDS TLC
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> "idle"]
Go(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "busy"]
Stop(p) == pc[p] = "busy" /\ pc' = [pc EXCEPT ![p] = "idle"]
Next == \E p \in Proc : Go(p) \/ Stop(p)
Spec == Init /\ [][Next]_pc /\ WF_pc(Next)
Sym == Permutations(Proc)
AllBusy == <>(\A p \in Proc : pc[p] = "busy")
====
SPECIFICATION Spec
CONSTANT Proc = {p1, p2, p3}
SYMMETRY Sym
PROPERTY AllBusy
