---- MODULE QuintBridge ----
(***************************************************************************)
(* A Quint verify call answered by Manyan: `quint verify` sends a request  *)
(* (what Quint's Apalache client sends in a CHECK: an init, a step, an     *)
(* invariant, a length, and for --inductive-invariant three such checks),  *)
(* the bridge runs the checker, and sends back the verdict with a trace in *)
(* ITF, or an error. Quint then prints one of `[ok]`, `[violation]` or an  *)
(* error, and exits 0 or 1.                                                *)
(*                                                                         *)
(* The model is a transition system of a few states, given by constants.   *)
(* The checker (Outcomes) may return any shortest-or-not trace of a        *)
(* violation: a trace is the checker's choice. Two oracles the bridge does *)
(* not use say what the verdict must be: Reach, states reached by steps,   *)
(* and IndHolds, the three conditions of an inductive invariant.           *)
(* Drop names the defects a hunt puts back.                                *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS States,         \* the states of the model
          Start,          \* Init: its states
          Edge,           \* Next: its steps, pairs of states
          Good,           \* the invariant: its states
          Ind,            \* the inductive invariant: its states
          MaxLen,         \* the largest --max-steps a request has
          CheckDeadlock,  \* a state with no step is an error
          Drop            \* defects: "length", "step", "trace", "error"

VARIABLES client,   \* "idle", "waiting", "done"
          req,      \* the request Quint sent
          srv,      \* "up", "down"
          pos,      \* how many checks of the request have run
          reply,    \* what the bridge sent back
          shown,    \* what Quint printed
          exit      \* Quint's exit status

vars == <<client, req, srv, pos, reply, shown, exit>>

None == [tag |-> "none"]

\* Two transition systems for the configs, as a cfg has no pairs: a cycle 0, 1, 2 and a step 3 -> 4 off it,
\* and a chain 0, 1, 2 that ends in a deadlock.
Cycle == {<<0, 1>>, <<1, 2>>, <<2, 0>>, <<3, 4>>}
Chain == {<<0, 1>>, <<1, 2>>}

Requests == [kind : {"check", "inductive"}, len : 0..MaxLen, valid : BOOLEAN]

Succ(s) == {t \in States : <<s, t>> \in Edge}

\* The checks of a request, as Quint's verify makes them: one, or three for an inductive invariant.
Args(r, n) ==
  IF r.kind = "check"
  THEN [starts |-> Start, len |-> r.len, inv |-> Good, dl |-> CheckDeadlock]
  ELSE CASE n = 1 -> [starts |-> Start, len |-> 0, inv |-> Ind, dl |-> FALSE]
         [] n = 2 -> [starts |-> Ind, len |-> 1, inv |-> Ind, dl |-> FALSE]
         [] OTHER -> [starts |-> Ind, len |-> 0, inv |-> Good, dl |-> FALSE]

Plan(r) == IF r.kind = "check" THEN <<1>>
           ELSE IF "step" \in Drop THEN <<1, 3>> ELSE <<1, 2, 3>>

\* What the bridge gives the checker of a request.
Sent(r) == [r EXCEPT !.len = IF "length" \in Drop THEN MaxLen ELSE @]

Paths(a) == {p \in UNION {[1..m -> States] : m \in 1..(a.len + 1)} :
               /\ p[1] \in a.starts
               /\ \A i \in 1..(Len(p) - 1) : <<p[i], p[i + 1]>> \in Edge}

Last(p) == p[Len(p)]

\* Every answer the checker may give to a check: a violation with a trace, a deadlock, or ok.
Outcomes(a) ==
  LET bad  == {p \in Paths(a) : Last(p) \notin a.inv}
      dead == {p \in Paths(a) : a.dl /\ Succ(Last(p)) = {}}
  IN IF bad # {} THEN [tag : {"violation"}, trace : bad]
     ELSE IF dead # {} THEN [tag : {"deadlock"}, trace : dead]
     ELSE {[tag |-> "ok", trace |-> <<>>]}

(* The oracles *)

Reach(starts, n) ==
  LET R[k \in 0..n] == IF k = 0 THEN starts
                       ELSE R[k - 1] \cup {t \in States : \E s \in R[k - 1] : <<s, t>> \in Edge}
  IN R[n]

CheckHolds(a) == LET R == Reach(a.starts, a.len)
                 IN /\ R \subseteq a.inv
                    /\ a.dl => \A s \in R : Succ(s) # {}

IndHolds == /\ Start \subseteq Ind
            /\ \A s \in Ind : Succ(s) \subseteq Ind
            /\ Ind \subseteq Good

Holds(r) == IF r.kind = "check" THEN CheckHolds(Args(r, 1)) ELSE IndHolds

Init == /\ client = "idle" /\ req = [kind |-> "check", len |-> 0, valid |-> TRUE]
        /\ srv = "up" /\ pos = 0 /\ reply = None /\ shown = "" /\ exit = 0

Send == /\ client = "idle"
        /\ client' = "waiting"
        /\ req' \in Requests
        /\ UNCHANGED <<srv, pos, reply, shown, exit>>

\* The connection is lost before an answer: no verdict, an error.
Down == /\ client = "waiting" /\ reply = None /\ srv = "up"
        /\ srv' = "down"
        /\ reply' = [tag |-> "err"]
        /\ UNCHANGED <<client, req, pos, shown, exit>>

\* A request the bridge does not accept (an init that is not there): an error.
Reject == /\ client = "waiting" /\ reply = None /\ srv = "up" /\ ~req.valid
          /\ reply' = [tag |-> "err"]
          /\ UNCHANGED <<client, req, srv, pos, shown, exit>>

\* The next check of the request. A check that fails ends it with its trace; the last that passes, with ok.
Check == /\ client = "waiting" /\ reply = None /\ srv = "up" /\ req.valid
         /\ \E o \in Outcomes(Args(Sent(req), Plan(req)[pos + 1])) :
              /\ pos' = pos + 1
              /\ reply' = IF o.tag # "ok" \/ pos + 1 = Len(Plan(req))
                          THEN [tag |-> o.tag, phase |-> Plan(req)[pos + 1],
                                trace |-> IF "trace" \in Drop /\ Len(o.trace) > 1
                                          THEN SubSeq(o.trace, 1, Len(o.trace) - 1) ELSE o.trace]
                          ELSE None
         /\ UNCHANGED <<client, req, srv, shown, exit>>

\* Quint reads the answer and prints: ok, violation (a deadlock too) or error.
Read == /\ client = "waiting" /\ reply # None
        /\ client' = "done"
        /\ shown' = CASE reply.tag = "ok" -> "ok"
                      [] reply.tag = "err" -> IF "error" \in Drop THEN "ok" ELSE "error"
                      [] OTHER -> "violation"
        /\ exit' = IF shown' = "ok" THEN 0 ELSE 1
        /\ UNCHANGED <<req, srv, pos, reply>>

Finished == client = "done" /\ UNCHANGED vars

Next == Send \/ Down \/ Reject \/ Check \/ Read \/ Finished

Spec == Init /\ [][Next]_vars

(* Guarantees *)

\* The verdict Quint prints is the checker's, and the checker's is the oracle's: `[ok]` exactly when
\* no behavior of up to --max-steps steps, or the three conditions, fail.
Verdict == client = "done" /\ reply.tag # "err" => (shown = "ok" <=> Holds(req))

\* A trace sent back is a behavior of the model: from a state of the check's init, by steps, within
\* the length, ending in a state that breaks the invariant (or has no step, for a deadlock).
TraceAllowed ==
  reply \in [tag : {"violation", "deadlock"}, phase : 1..3, trace : Seq(States)] =>
    LET a == Args(req, reply.phase)
        t == reply.trace
    IN /\ Len(t) \in 1..(a.len + 1)
       /\ t[1] \in a.starts
       /\ \A i \in 1..(Len(t) - 1) : <<t[i], t[i + 1]>> \in Edge
       /\ IF reply.tag = "violation" THEN Last(t) \notin a.inv ELSE a.dl /\ Succ(Last(t)) = {}

\* An error is an error: no ok, exit 1; and the bridge gives one only for a request it cannot take or a lost connection.
ErrorIsError == /\ reply.tag = "err" => (req.valid => srv = "down")
                /\ (client = "done" /\ reply.tag = "err") => (shown = "error" /\ exit = 1)

\* Quint's exit status is 0 exactly when it printed ok.
Exit == client = "done" => (exit = 0 <=> shown = "ok")

\* A request gets one answer, and a check that fails has no more after it.
Answered == /\ pos \in 0..Len(Plan(req))
            /\ reply.tag \in {"ok", "violation", "deadlock"} => pos >= 1

\* Not a guarantee: a hunt that the end is reachable.
NotDone == client # "done"

====
