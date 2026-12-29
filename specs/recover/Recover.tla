---- MODULE Recover ----
(***************************************************************************)
(* -checkpoint and -recover, as the user sees them: a check killed at any  *)
(* moment and recovered from its last checkpoint, any number of times,     *)
(* ends with the report an uninterrupted check prints: the same verdict,   *)
(* states and coverage counts. A check recovered from the checkpoint of    *)
(* another model is refused, and is never refused for being its own.       *)
(*                                                                         *)
(* The check expands the states one at a time; the levels end at EndSet.   *)
(* At the end of a level it counts a coverage graph and, from LiveLevel    *)
(* states expanded and at each four times as many as at the last, looks    *)
(* for a violated temporal property in the states so far: one it can see   *)
(* from ViolN states on ends the check there, with those counts. The       *)
(* checkpoint, written to a temporary file and then renamed, keeps what    *)
(* the report depends on, but for what Saved leaves out: a field left out  *)
(* is what a recovered check forgets, and each hunt is a fault found so    *)
(* (#1473: the last check; #1562: the coverage count). IdTimed: the        *)
(* model's name holds the time of the run, as TLC's _PossibleModule_N does *)
(* (#1636).                                                                *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS EndSet, LiveLevel, ViolN, Saved, IdTimed, MaxCrashes, Models

\* A checkpoint file that does not exist.
None == [e |-> -1, chk |-> 0, cov |-> 0, name |-> <<"", 0>>, of |-> ""]

Last == CHOOSE m \in EndSet : \A x \in EndSet : x <= m

VARIABLES e,        \* the states expanded
          chk,      \* the states expanded at the last look for a violation
          cov,      \* the coverage graphs counted
          tmp, cp,  \* the checkpoint files: none, or what they keep and the model's name
          phase,    \* "run", "down", "ended", "refused"
          report,   \* what the check printed
          crashes,
          clock,    \* the time each run started
          model,    \* the model the run is of
          first     \* the model of the first run

vars == <<e, chk, cov, tmp, cp, phase, report, crashes, clock, model, first>>

Fires(n, last) == n \in EndSet /\ n >= LiveLevel /\ n >= 4 * last

\* The uninterrupted check: the states expanded at the last look, after n.
RECURSIVE Look(_)
Look(n) == IF n = 0 THEN 0 ELSE IF Fires(n, Look(n - 1)) THEN n ELSE Look(n - 1)

Done(n) == n = Last \/ (Fires(n, Look(n - 1)) /\ n >= ViolN)
Passed(n) == Cardinality({x \in EndSet : x <= n})

\* The report of the uninterrupted check: where it ended, with its coverage count.
Ref == LET end == CHOOSE n \in 1..Last : Done(n) /\ \A m \in 1..(n - 1) : ~Done(m)
       IN <<end, Passed(end)>>

Name(m, t) == <<m, IF IdTimed THEN t ELSE 0>>

Init == /\ e = 0 /\ chk = 0 /\ cov = 0
        /\ tmp = None /\ cp = None
        /\ phase = "run" /\ report = <<>> /\ crashes = 0
        /\ clock = 0 /\ model \in Models /\ first = model

\* It expands a state; at the end of a level it counts a graph, and may look
\* for a violation, which ends the check.
Expand == /\ phase = "run" /\ e < Last
          /\ e' = e + 1
          /\ cov' = IF e + 1 \in EndSet THEN cov + 1 ELSE cov
          /\ chk' = IF Fires(e + 1, chk) THEN e + 1 ELSE chk
          /\ IF (Fires(e + 1, chk) /\ e + 1 >= ViolN) \/ e + 1 = Last
             THEN phase' = "ended" /\ report' = <<e + 1, cov'>>
             ELSE phase' = phase /\ report' = report
          /\ UNCHANGED <<tmp, cp, crashes, clock, model, first>>

\* A checkpoint is written to a temporary file, and then renamed.
Snapshot == [e |-> e, chk |-> IF "chk" \in Saved THEN chk ELSE 0,
             cov |-> IF "cov" \in Saved THEN cov ELSE 0, name |-> Name(model, clock), of |-> model]

Write == /\ phase = "run" /\ tmp = None
         /\ tmp' = Snapshot
         /\ UNCHANGED <<e, chk, cov, cp, phase, report, crashes, clock, model, first>>

Rename == /\ tmp # None
          /\ cp' = tmp /\ tmp' = None
          /\ UNCHANGED <<e, chk, cov, phase, report, crashes, clock, model, first>>

\* The process is killed: what it kept in memory is lost, and a temporary file stays.
Crash == /\ phase = "run" /\ crashes < MaxCrashes
         /\ phase' = "down" /\ crashes' = crashes + 1
         /\ UNCHANGED <<e, chk, cov, tmp, cp, report, clock, model, first>>

\* -recover, of a model that may be another: refused if the checkpoint's name is not its own.
Recover == /\ phase = "down"
           /\ \E m \in Models :
                /\ model' = m /\ clock' = clock + 1
                /\ IF cp # None /\ cp.name = Name(m, clock + 1)
                   THEN /\ phase' = "run" /\ e' = cp.e /\ chk' = cp.chk /\ cov' = cp.cov
                   ELSE /\ phase' = "refused" /\ UNCHANGED <<e, chk, cov>>
           /\ tmp' = None
           /\ UNCHANGED <<cp, report, crashes, first>>

Next == \/ Expand \/ Write \/ Rename \/ Crash \/ Recover
        \/ (phase \in {"ended", "refused"} /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Expand) /\ WF_vars(Rename) /\ WF_vars(Recover)

(* Guarantees *)

\* However often it was killed, the report is the uninterrupted check's.
Same == phase = "ended" => report = Ref

\* A checkpoint of a model is not read for another, and its own is not refused.
Refusal == phase = "refused" => (cp = None \/ model # cp.of)
Mixing == phase = "ended" => model = first

Ends == <>(phase \in {"ended", "refused"})

====
