---- MODULE LiveArg ----
\* A temporal operator applied to a value, and a LET of one: each process
\* is done at last.
EXTENDS Naturals
CONSTANT Procs
VARIABLE pc
Step(p) == pc[p] < 2 /\ pc' = [pc EXCEPT ![p] = pc[p] + 1]
Init == pc = [p \in Procs |-> 0]
Next == \E p \in Procs : Step(p)
Spec == Init /\ [][Next]_pc /\ \A p \in Procs : WF_pc(Step(p))
Done(p) == <>(pc[p] = 2)
Live == \A p \in Procs : Done(p)
Live1 == Done(1)
Live2 == \A p \in Procs : <>(pc[p] = 2)
Live3 == [](LET c == 2 IN <>(pc[1] = c))
====
