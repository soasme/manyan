---- MODULE FairAll ----
\* open:
\* Each process, weakly fair, ends: WF1 of each p \in Procs, its premises
\* of each, and \A p \in Procs : WF_vars(Step(p)).
EXTENDS TLAPS
CONSTANT Procs
VARIABLE done
vars == done
Init == done = {}
Step(p) == p \notin done /\ done' = done \cup {p}
Next == \E p \in Procs : Step(p)
Spec == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Step(p))
THEOREM Live == Spec => \A p \in Procs : (p \notin done) ~> (p \in done)
<1>1. ASSUME NEW p \in Procs PROVE p \notin done /\ [Next]_vars => (p \notin done)' \/ (p \in done)'
  OBVIOUS
<1>2. ASSUME NEW p \in Procs PROVE p \notin done /\ <<Next /\ Step(p)>>_vars => (p \in done)'
  BY DEF Step, vars
<1>3. ASSUME NEW p \in Procs PROVE p \notin done => ENABLED <<Step(p)>>_vars
  BY DEF Step, vars
<1> QED
  BY <1>1, <1>2, <1>3 DEF Spec
====
