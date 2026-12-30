---- MODULE lower_symmetry_trace ----
\* -comp under SYMMETRY (specs/comp-symmetry): a state's words hashed under
\* each permutation, the least kept, as the engine's fingerprint. Procs
\* joins or leaves s, votes for a member, a vote elects x: symmetric in
\* Procs: the trace is of the states found, not of their classes.
EXTENDS TLC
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
Calm == ~(x # None /\ s = Procs)
Perms == Permutations(Procs)
====
CONSTANT Procs = {p1, p2, p3}
INIT Init
NEXT Next
INVARIANT TypeOK Calm
SYMMETRY Perms
