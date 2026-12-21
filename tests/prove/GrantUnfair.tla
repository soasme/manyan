---- MODULE GrantUnfair ----
\* open: Live_13 Live_qed
\* Release, not Grant, weakly fair: <1>3 is false, and WF1 for Release is not what <1>2 says.
EXTENDS TLAPS
VARIABLES pc, req
vars == <<pc, req>>
Init == pc = "idle" /\ req = FALSE
Request == pc = "idle" /\ pc' = "waiting" /\ req' = TRUE
Grant == pc = "waiting" /\ pc' = "cs" /\ req' = req
Release == pc = "cs" /\ pc' = "idle" /\ req' = FALSE
Next == Request \/ Grant \/ Release
Spec == Init /\ [][Next]_vars /\ WF_vars(Release)
Waiting == pc = "waiting"
InCS == pc = "cs"
THEOREM Live == Spec => (Waiting ~> InCS)
<1>1. Waiting /\ [Next]_vars => Waiting' \/ InCS'
  BY DEF Waiting, InCS, Next, Request, Grant, Release, vars
<1>2. Waiting /\ <<Next /\ Grant>>_vars => InCS'
  BY DEF Waiting, InCS, Grant, vars
<1>3. Waiting => ENABLED <<Release>>_vars
  BY DEF Waiting, Release, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
====
