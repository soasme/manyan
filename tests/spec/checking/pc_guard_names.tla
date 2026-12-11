---- MODULE pc_guard_names ----
\* Actions guarded as PlusCal's, pc[self] = "label": passed over where pc
\* holds another string at self, run where it holds a number, whose
\* comparison with a string is an error.
EXTENDS Naturals
VARIABLES pc, n
Init == pc = [p \in {"p", "q"} |-> "a"] /\ n = 0
A(self) == /\ pc[self] = "a"
           /\ pc' = [pc EXCEPT ![self] = "b"]
           /\ n' = n + 1
B(self) == /\ pc[self] = "b"
           /\ pc' = [pc EXCEPT ![self] = IF n > 2 /\ self = "q" THEN 7 ELSE "a"]
           /\ n' = n + 1
C(self) == /\ pc[self] = "c"
           /\ UNCHANGED <<pc, n>>
Next == \E self \in {"p", "q"} : A(self) \/ B(self) \/ C(self)
====
INIT Init
NEXT Next
