---- MODULE lower_symmetry_constraint ----
\* -comp under SYMMETRY with a CONSTRAINT: TLC evaluates the constraint of
\* the state found, not of its class, so the packed search checks it before
\* the lookup. A state with all of Procs in s is found, outside the model.
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Procs
VARIABLES x, f, s
None == "none"
TypeOK == x \in Procs \cup {None} /\ f \in [Procs -> Procs \cup {None}] /\ s \in SUBSET Procs
Init == x = None /\ f = [q \in Procs |-> None] /\ s = {}
Join == \E q \in Procs : s' = s \cup {q} /\ UNCHANGED <<x, f>>
Leave == \E q \in s : q # x /\ (\A r \in Procs : f[r] # q) /\ s' = s \ {q} /\ UNCHANGED <<x, f>>
Vote == \E q \in Procs, r \in s : f' = [f EXCEPT ![q] = r] /\ UNCHANGED <<x, s>>
Elect == IF x = None THEN \E q \in Procs : f[q] # None /\ x' = f[q] /\ UNCHANGED <<f, s>>
         ELSE x' = None /\ f' = [q \in Procs |-> None] /\ UNCHANGED s
Next == Join \/ Leave \/ Vote \/ Elect
Few == Cardinality(s) < 3
Perms == Permutations(Procs)
====
CONSTANT Procs = {p1, p2, p3}
INIT Init
NEXT Next
INVARIANT TypeOK
CONSTRAINT Few
SYMMETRY Perms
