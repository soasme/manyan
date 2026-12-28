---- MODULE ExceptSplit ----
\* open:
\* A step that is a disjunction of actions, each an EXCEPT of one cell of a
\* function: each action is read for its own update.
EXTENDS TLAPS
CONSTANT RM
VARIABLE st
TypeOK == st \in [RM -> {"working", "prepared", "committed", "aborted"}]
Init == st = [r \in RM |-> "working"]
canCommit == \A r \in RM : st[r] \in {"prepared", "committed"}
notCommitted == \A r \in RM : st[r] # "committed"
Prepare(r) == /\ st[r] = "working"
              /\ st' = [st EXCEPT ![r] = "prepared"]
Decide(r) == \/ /\ st[r] = "prepared"
                /\ canCommit
                /\ st' = [st EXCEPT ![r] = "committed"]
             \/ /\ st[r] \in {"working", "prepared"}
                /\ notCommitted
                /\ st' = [st EXCEPT ![r] = "aborted"]
Next == \E r \in RM : Prepare(r) \/ Decide(r)
Spec == Init /\ [][Next]_st
Consistent == \A p, q \in RM : ~(st[p] = "aborted" /\ st[q] = "committed")
Inv == TypeOK /\ Consistent
THEOREM Safe == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Consistent
<1>2. Inv /\ [Next]_st => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_st PROVE Inv'
    OBVIOUS
  <2>. USE DEF Inv, TypeOK, Consistent
  <2>1. ASSUME NEW r \in RM, Prepare(r) PROVE Inv'
    BY <2>1 DEF Prepare
  <2>2. ASSUME NEW r \in RM, Decide(r) PROVE Inv'
    BY <2>2 DEF Decide, canCommit, notCommitted
  <2>3. CASE UNCHANGED st
    BY <2>3
  <2>. QED  BY <2>1, <2>2, <2>3 DEF Next
<1>. QED  BY <1>1, <1>2, PTL DEF Spec, Inv
====
