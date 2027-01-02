---- MODULE QuintRouting ----
(***************************************************************************)
(* Quint hands a verify request to Manyan, which sends it to the checker   *)
(* that `-backend NAME` names, and gives the answer back (#2155). A        *)
(* request has a backend and the flags Quint sets that change the outcome  *)
(* (--max-steps, --temporal, ...). Manyan gives the checker the request in *)
(* the form the checker takes (TLA+ for the TLC family, Quint's JSON IR    *)
(* for Apalache), with every flag the checker has a counterpart for, and   *)
(* refuses a request with a flag it has none for: it never drops one. The  *)
(* checker may be missing (not installable) or die. Quint reads the        *)
(* answer as it reads TLC's and Apalache's: a verdict, a trace as ITF, an  *)
(* exit status. Requests overlap, and their answers come back in any order.*)
(*                                                                         *)
(* A checker's verdict on a request is a function of both, so two checkers *)
(* disagree on some requests, as TLC and Apalache do on a bounded check.   *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Reqs,          \* requests in flight at once
          Backends,      \* the checkers `-backend` runs, each a number (1 is Apalache, 2 TLC, 3 tlc-rs)
          Flags,         \* the flags of Quint that change a verdict
          Bounds,        \* --max-steps is a depth bound for every checker (the others stop after that many steps), or only Apalache has it
          Supports,      \* a function from a checker to the flags it has a counterpart for
          Form,          \* a function from a checker to the form it takes: "tla" or "ir"
          TextTrace,     \* the checkers whose trace is not ITF
          RouteChosen,   \* the request goes to the checker it names, and to no other
          Refuse,        \* a flag the checker has no counterpart for is refused, not dropped
          OwnForm,       \* the request is built in the checker's own form
          Report,        \* a missing or dead checker is an error, not a pass
          MatchById,     \* an answer goes to the request it answers
          ToItf          \* a trace that is not ITF is turned into ITF, state for state

VARIABLES req,     \* each request: the backend it names and its flags
          status,  \* each checker: "up", "missing" or "dies"
          phase,   \* each request: "new", "sent", "ran" or "done"
          sent,    \* what Manyan built: the checker, its form, the flags it kept
          ran,     \* every run: a request and the checker that ran it
          msgs,    \* answers on their way back
          seen     \* what Quint reads: a verdict, a trace, an exit status, a reason

vars == <<req, status, phase, sent, ran, msgs, seen>>

Says(b, r) == IF (b + r) % 2 = 0 THEN "violation" ELSE "ok"
States(b, r) == IF Says(b, r) = "violation" THEN <<100 * b + r>> ELSE <<>>
Exit(v) == IF v = "ok" THEN 0 ELSE IF v = "violation" THEN 12 ELSE 255
Read(code) == IF code = 0 THEN "ok" ELSE IF code \in 10..14 THEN "violation" ELSE "failure"

Blocked(r) == sent[r].flags \ Supports[sent[r].to] # {}

Init == /\ req \in [Reqs -> [backend : Backends, flags : SUBSET Flags]]
        /\ status \in [Backends -> {"up", "missing", "dies"}]
        /\ phase = [r \in Reqs |-> "new"]
        /\ sent = [r \in Reqs |-> <<>>]
        /\ ran = {} /\ msgs = {} /\ seen = [r \in Reqs |-> <<>>]

Failure(why) == [verdict |-> "failure", states |-> <<>>, code |-> 255, why |-> why]

\* Manyan builds the request for a checker: the one named, in its own form.
Route(r) ==
  /\ phase[r] = "new"
  /\ \E b \in IF RouteChosen THEN {req[r].backend} ELSE Backends :
       LET f == IF OwnForm THEN Form[b] ELSE "tla"
           kept == req[r].flags
       IN sent' = [sent EXCEPT ![r] = [to |-> b, form |-> f, flags |-> kept]]
  /\ phase' = [phase EXCEPT ![r] = "sent"]
  /\ UNCHANGED <<req, status, ran, msgs, seen>>

\* A flag with no counterpart: refuse, and run nothing.
RefuseFlag(r) ==
  /\ Refuse /\ phase[r] = "sent" /\ Blocked(r)
  /\ seen' = [seen EXCEPT ![r] = Failure("refused")]
  /\ phase' = [phase EXCEPT ![r] = "done"]
  /\ UNCHANGED <<req, status, sent, ran, msgs>>

\* The checker runs the request, and answers with its own verdict and trace.
Run(r) ==
  /\ phase[r] = "sent" /\ ~(Refuse /\ Blocked(r))
  /\ LET b == sent[r].to
         ans == CASE status[b] = "up" ->
                       [r |-> r, b |-> b, verdict |-> Says(b, r), states |-> States(b, r),
                        code |-> Exit(Says(b, r)), text |-> b \in TextTrace, why |-> ""]
                  [] status[b] = "missing" ->
                       [r |-> r, b |-> b, verdict |-> IF Report THEN "failure" ELSE "ok", states |-> <<>>,
                        code |-> IF Report THEN 255 ELSE 0, text |-> FALSE, why |-> "missing"]
                  [] OTHER ->
                       [r |-> r, b |-> b, verdict |-> IF Report THEN "failure" ELSE "ok", states |-> <<>>,
                        code |-> IF Report THEN 255 ELSE 0, text |-> FALSE, why |-> "died"]
     IN msgs' = msgs \cup {ans}
  /\ ran' = ran \cup {<<r, sent[r].to>>}
  /\ phase' = [phase EXCEPT ![r] = "ran"]
  /\ UNCHANGED <<req, status, sent, seen>>

\* Manyan gives an answer to Quint.
Return ==
  \E m \in msgs :
    \E t \in IF MatchById THEN {m.r} ELSE {q \in Reqs : phase[q] = "ran"} :
      /\ phase[t] = "ran"
      /\ seen' = [seen EXCEPT ![t] = [verdict |-> Read(m.code), code |-> m.code, why |-> m.why,
                                       states |-> IF m.text /\ ~ToItf THEN <<>> ELSE m.states]]
      /\ phase' = [phase EXCEPT ![t] = "done"]
      /\ msgs' = msgs \ {m}
      /\ UNCHANGED <<req, status, sent, ran>>

Done == /\ \A r \in Reqs : phase[r] = "done"
        /\ UNCHANGED vars

Next == \/ \E r \in Reqs : Route(r) \/ RefuseFlag(r) \/ Run(r)
        \/ Return
        \/ Done

Spec == Init /\ [][Next]_vars /\ WF_vars(Next /\ ~Done)

SupportsOf == [b \in Backends |-> IF b = 1 \/ Bounds THEN Flags ELSE Flags \ {"steps"}]
FormOf == [b \in Backends |-> IF b = 1 THEN "ir" ELSE "tla"]

TypeOK == /\ phase \in [Reqs -> {"new", "sent", "ran", "done"}]
          /\ \A r \in Reqs : phase[r] # "new" => sent[r].to \in Backends
          /\ \A m \in msgs : m.b \in Backends /\ m.r \in Reqs

Chosen(r) == req[r].backend

\* Quint sees the chosen checker's verdict, trace and exit status, exactly.
SeesChosen ==
  \A r \in Reqs :
    phase[r] = "done" /\ status[Chosen(r)] = "up" /\ req[r].flags \subseteq Supports[Chosen(r)] =>
      /\ seen[r].verdict = Says(Chosen(r), r)
      /\ seen[r].states = States(Chosen(r), r)
      /\ seen[r].code = Exit(Says(Chosen(r), r))

\* No request goes to a checker that was not named.
OnlyChosen == \A p \in ran : p[2] = Chosen(p[1])

\* A checker that is missing or dies, or a flag it has no counterpart for, is an error.
NeverPass ==
  \A r \in Reqs :
    phase[r] = "done" /\ (status[Chosen(r)] # "up" \/ ~(req[r].flags \subseteq Supports[Chosen(r)])) =>
      seen[r].verdict = "failure" /\ seen[r].why # ""

\* A checker is given the request in its own form.
OwnFormGiven == \A r \in Reqs : phase[r] # "new" => sent[r].form = Form[sent[r].to]

\* No flag that changes the verdict is left out of a request that runs.
NoDrop == \A p \in ran : req[p[1]].flags \subseteq Supports[p[2]]

Answered == \A r \in Reqs : <>(phase[r] = "done")

====
