---- MODULE CounterexampleItf ----
(***************************************************************************)
(* `-run-dir DIR` writes a counterexample to DIR in ITF, the JSON trace    *)
(* format of docs/traces.md, whichever checker finds it: Manyan's own      *)
(* (explicit or symbolic), a checker of TLC's family through `-backend`,   *)
(* whose trace is text that Manyan translates, or Apalache, which writes   *)
(* ITF itself and whose file Manyan leaves as it is. A checker that has no *)
(* counterpart is refused and not run.                                     *)
(*                                                                         *)
(* A state here is the value of one variable. A trace is a sequence of     *)
(* states and, for a lasso, the index of the state the last one steps back *)
(* to. The file of a deadlock is violation0.itf.json, any other            *)
(* violation's violation1.itf.json, and the last is also violation.itf.json*)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Kind,         \* the checker: "engine", "text" (TLC's family), "itf" (Apalache) or "other"
          Drop,         \* a translation leaves out the first state
          Rewrite,      \* a checker's own ITF is written again by Manyan, its states numbered from 1
          Say,          \* a counterexample Manyan cannot read is said on standard error
          KeepStatus,   \* the exit status stays the checker's whatever the translation did
          Always        \* a file is written only for a violation or a deadlock

Vals == 0..2
Traces == {[states |-> s, loop |-> l] : s \in [1..2 -> Vals] \cup [1..3 -> Vals], l \in -1..2}
ValidTraces == {t \in Traces : t.loop < Len(t.states)}

VARIABLES verdict,    \* what the checker found: "pass", "violation", "deadlock" or "failure"
          trace,      \* its counterexample
          readable,   \* whether its text is one Manyan can read
          phase,      \* "new", "ran" or "done"
          files,      \* the files of DIR: a name and the document in it
          say,        \* what Manyan said on standard error
          status      \* the exit status

vars == <<verdict, trace, readable, phase, files, say, status>>

Exit(v) == CASE v = "pass" -> 0 [] v = "deadlock" -> 11 [] v = "violation" -> 12 [] OTHER -> 255

\* The document of a trace: each state numbered from 0, or from 1 if rewritten.
Doc(t, from) == [states |-> [i \in 1..Len(t.states) |-> [index |-> i - 1 + from, x |-> t.states[i]]], loop |-> t.loop]
Written(d) == IF verdict = "deadlock" THEN [violation0 |-> d, violation |-> d] ELSE [violation1 |-> d, violation |-> d]

Init == /\ verdict = "failure" /\ trace = [states |-> <<0>>, loop |-> -1] /\ readable = TRUE
        /\ phase = "new" /\ files = <<>> /\ say = "" /\ status = 0

\* The checker runs, unless it has no counterpart: then nothing runs.
Run == /\ phase = "new"
       /\ IF Kind = "other"
          THEN /\ phase' = "done" /\ status' = 255 /\ say' = "no counterpart"
               /\ UNCHANGED <<verdict, trace, readable, files>>
          ELSE /\ verdict' \in {"pass", "violation", "deadlock", "failure"}
               /\ trace' \in ValidTraces
               /\ readable' \in BOOLEAN
               /\ phase' = "ran" /\ UNCHANGED <<files, say, status>>

Mine == IF Drop /\ Len(trace.states) > 1 THEN [trace EXCEPT !.states = Tail(trace.states), !.loop = IF trace.loop > 0 THEN trace.loop - 1 ELSE -1] ELSE trace

Write == /\ phase = "ran" /\ phase' = "done"
         /\ UNCHANGED <<verdict, trace, readable>>
         /\ LET wanted == Always \/ verdict \in {"violation", "deadlock"}
                unread == Kind = "text" /\ ~readable
            IN /\ files' = IF ~wanted \/ unread THEN <<>>
                           ELSE Written(Doc(IF Kind = "text" THEN Mine ELSE trace, IF Kind = "itf" /\ Rewrite THEN 1 ELSE 0))
               /\ say' = IF wanted /\ unread /\ Say THEN "not written" ELSE ""
               /\ status' = IF wanted /\ unread /\ ~KeepStatus THEN 0 ELSE Exit(verdict)

Done == phase = "done" /\ UNCHANGED vars

Next == Run \/ Write \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

Names == {"violation0", "violation1", "violation"}

TypeOK == /\ verdict \in {"pass", "violation", "deadlock", "failure"}
          /\ phase \in {"new", "ran", "done"}
          /\ say \in {"", "not written", "no counterpart"}
          /\ status \in {0, 11, 12, 255}

\* A file is only of a counterexample: a pass or a failure writes none.
OnlyOfViolation == phase = "done" /\ files # <<>> => verdict \in {"violation", "deadlock"}
\* The states in the file are the counterexample's, in order, none added or left out, with its loop.
Faithful == phase = "done" /\ files # <<>> =>
              /\ Len(files.violation.states) = Len(trace.states)
              /\ files.violation.loop = trace.loop
              /\ \A i \in 1..Len(trace.states) : files.violation.states[i].x = trace.states[i]
\* A state's index is its place, from 0, as in any ITF trace; a checker's own file is as it wrote it.
Numbered == phase = "done" /\ files # <<>> => \A i \in 1..Len(files.violation.states) : files.violation.states[i].index = i - 1
\* A deadlock is violation0, any other violation violation1, and the last is also violation.
Named == phase = "done" /\ files # <<>> => DOMAIN files = IF verdict = "deadlock" THEN {"violation0", "violation"} ELSE {"violation1", "violation"}
\* What Manyan could not write it says, and the exit status is the checker's, or 255 for one not run.
Said == phase = "done" /\ Kind = "text" /\ verdict \in {"violation", "deadlock"} /\ ~readable => files = <<>> /\ say = "not written"
StatusKept == phase = "done" => status = IF Kind = "other" THEN 255 ELSE Exit(verdict)
\* A checker with no counterpart is not run: no file, and a reason.
Refused == phase = "done" /\ Kind = "other" => files = <<>> /\ say = "no counterpart"

Ends == <>(phase = "done")

====
