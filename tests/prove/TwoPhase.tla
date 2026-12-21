---- MODULE TwoPhase ----
\* open:
\* Two-phase commit, after Lamport's TwoPhase: no resource manager commits
\* while another aborts, for any set RM of them.
EXTENDS TLAPS
CONSTANT RM
VARIABLES rmState, tmState, tmPrepared, msgs
vars == <<rmState, tmState, tmPrepared, msgs>>
Messages == [type : {"Prepared"}, rm : RM] \cup [type : {"Commit", "Abort"}]
TypeOK ==
  /\ rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
  /\ tmState \in {"init", "committed", "aborted"}
  /\ tmPrepared \subseteq RM
  /\ msgs \subseteq Messages
Init ==
  /\ rmState = [r \in RM |-> "working"]
  /\ tmState = "init"
  /\ tmPrepared = {}
  /\ msgs = {}
TMRcvPrepared(r) ==
  /\ tmState = "init"
  /\ [type |-> "Prepared", rm |-> r] \in msgs
  /\ tmPrepared' = tmPrepared \cup {r}
  /\ UNCHANGED <<rmState, tmState, msgs>>
TMCommit ==
  /\ tmState = "init"
  /\ tmPrepared = RM
  /\ tmState' = "committed"
  /\ msgs' = msgs \cup {[type |-> "Commit"]}
  /\ UNCHANGED <<rmState, tmPrepared>>
TMAbort ==
  /\ tmState = "init"
  /\ tmState' = "aborted"
  /\ msgs' = msgs \cup {[type |-> "Abort"]}
  /\ UNCHANGED <<rmState, tmPrepared>>
RMPrepare(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
  /\ msgs' = msgs \cup {[type |-> "Prepared", rm |-> r]}
  /\ UNCHANGED <<tmState, tmPrepared>>
RMChooseToAbort(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>
RMRcvCommitMsg(r) ==
  /\ [type |-> "Commit"] \in msgs
  /\ rmState' = [rmState EXCEPT ![r] = "committed"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>
RMRcvAbortMsg(r) ==
  /\ [type |-> "Abort"] \in msgs
  /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>
Next ==
  \/ TMCommit \/ TMAbort
  \/ \E r \in RM :
       TMRcvPrepared(r) \/ RMPrepare(r) \/ RMChooseToAbort(r)
         \/ RMRcvCommitMsg(r) \/ RMRcvAbortMsg(r)
Spec == Init /\ [][Next]_vars
Consistent == \A r1, r2 \in RM : ~ (rmState[r1] = "aborted" /\ rmState[r2] = "committed")
Inv ==
  /\ TypeOK
  /\ \A r \in RM : rmState[r] = "working" => [type |-> "Prepared", rm |-> r] \notin msgs
  /\ \A r \in tmPrepared : [type |-> "Prepared", rm |-> r] \in msgs
  /\ ([type |-> "Commit"] \in msgs <=> tmState = "committed")
  /\ ([type |-> "Abort"] \in msgs <=> tmState = "aborted")
  /\ (tmState = "committed" => tmPrepared = RM)
  /\ \A r \in RM : rmState[r] = "committed" => tmState = "committed"
  /\ \A r \in RM : rmState[r] = "aborted" => tmState # "committed"
  /\ \A r \in RM : rmState[r] = "aborted" /\ [type |-> "Prepared", rm |-> r] \in msgs => tmState = "aborted"
THEOREM Safety == Spec => []Consistent
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Messages
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, TypeOK, Messages, Next, vars, TMRcvPrepared, TMCommit, TMAbort,
         RMPrepare, RMChooseToAbort, RMRcvCommitMsg, RMRcvAbortMsg
<1>3. Inv => Consistent
  BY DEF Inv, Consistent
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
====
