---- MODULE RunEnd ----
(***************************************************************************)
(* How a check ends: with its verdict, at -timeout or -memory, or killed  *)
(* by a signal, at any moment; its exit status and -result FILE.          *)
(*                                                                         *)
(* Workers expand N states, one of them maybe violating an invariant. A   *)
(* violation is reached once the checking process takes it from the       *)
(* worker that saw it; it then rebuilds the trace, ReportSteps of work.   *)
(* The manual (Limits) orders the ends: a verdict reached first stands,   *)
(* and an error being reported when the time runs out has Grace more      *)
(* (10 seconds) to be reported whole. It orders neither -timeout against  *)
(* -memory, nor -memory against a report under way, so either may win.    *)
(* A check killed by a signal has no status. FILE is written however the  *)
(* run ends, whole, but a run that is killed may leave none: never one    *)
(* of an earlier run, which is removed as this one starts.                *)
(*                                                                         *)
(* The design is Write = "renamed" (a temporary file, renamed), When =    *)
(* "end" and Cut = "grace"; each hunt changes one. Write = "opened",      *)
(* FILE truncated at the start and written at the end, is the code's, a   *)
(* fault (#1922).                                                          *)
(*                                                                         *)
(* Out of scope: an output that cannot be written (output/), how much     *)
(* -memory's stop allocates (memory/), a worker that dies (workers/).     *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Workers, N,
          ReportSteps,  \* the work of a violation's report
          Grace,        \* the time a report has past -timeout
          Write,        \* FILE "renamed" into place, written "inplace", or "opened" at the start
          When,         \* FILE written at the run's "end", or with the "verdict"
          Cut           \* a report under way is cut after its "grace", or "at-once"

VARIABLES phase,    \* "search", "report", "print", "write", "exited", "killed"
          n,        \* the states expanded
          bad,      \* the state that violates, 0 for none
          seen,     \* the workers that saw the violation
          verdict,  \* "none", "ok" or "violated": what the checking process reached
          left,     \* the report's work to do
          grace,    \* the time the report still has
          time, mem,\* the limit is past
          status,   \* the status chosen, -1 before
          counts,   \* the states the report counts, -1 before
          file,     \* FILE
          exit      \* the exit status, -1 while running

vars == <<phase, n, bad, seen, verdict, left, grace, time, mem, status, counts, file, exit>>

Signalled == -2   \* no status: the shell's 128 and the signal
Absent == [kind |-> "absent", status |-> -1, counts |-> -1]
Partial == [kind |-> "partial", status |-> -1, counts |-> -1]
Whole(s, c) == [kind |-> "whole", status |-> s, counts |-> c]

Init == /\ phase = "search" /\ n = 0 /\ bad \in 0..N /\ seen = {}
        /\ verdict = "none" /\ left = ReportSteps /\ grace = Grace
        /\ time = FALSE /\ mem = FALSE /\ status = -1 /\ counts = -1
        /\ file = IF Write = "opened" THEN Partial ELSE Absent
        /\ exit = -1

Expand(w) == /\ phase = "search" /\ w \notin seen /\ n < N
             /\ n' = n + 1
             /\ seen' = IF n + 1 = bad THEN seen \cup {w} ELSE seen
             /\ UNCHANGED <<phase, bad, verdict, left, grace, time, mem, status, counts, file, exit>>

\* The checking process takes a violation from the worker that saw it.
Take == /\ phase = "search" /\ seen # {}
        /\ verdict' = "violated" /\ phase' = "report"
        /\ file' = IF When = "verdict" THEN Whole(12, n) ELSE file
        /\ UNCHANGED <<n, bad, seen, left, grace, time, mem, status, counts, exit>>

Finish == /\ phase = "search" /\ seen = {} /\ n = N
          /\ verdict' = "ok" /\ status' = 0 /\ phase' = "print"
          /\ file' = IF When = "verdict" THEN Whole(0, n) ELSE file
          /\ UNCHANGED <<n, bad, seen, left, grace, time, mem, counts, exit>>

Report == /\ phase = "report"
          /\ IF left > 0 THEN left' = left - 1 /\ UNCHANGED <<status, phase>>
             ELSE status' = 12 /\ phase' = "print" /\ UNCHANGED left
          /\ UNCHANGED <<n, bad, seen, verdict, grace, time, mem, counts, file, exit>>

\* Time passes a limit, or a report's grace.
Late == /\ phase \in {"search", "report"} /\ ~time /\ time' = TRUE
        /\ UNCHANGED <<phase, n, bad, seen, verdict, left, grace, mem, status, counts, file, exit>>
Full == /\ phase \in {"search", "report"} /\ ~mem /\ mem' = TRUE
        /\ UNCHANGED <<phase, n, bad, seen, verdict, left, grace, time, status, counts, file, exit>>
Tick == /\ phase = "report" /\ time /\ grace > 0 /\ grace' = grace - 1
        /\ UNCHANGED <<phase, n, bad, seen, verdict, left, time, mem, status, counts, file, exit>>

\* A limit past stops the check, its status the limit's.
Stop(s) == /\ \/ phase = "search"
              \/ phase = "report" /\ (s = 124 => grace = 0 \/ Cut = "at-once")
           /\ \/ s = 124 /\ time
              \/ s = 125 /\ mem
           /\ status' = s /\ phase' = "print"
           /\ UNCHANGED <<n, bad, seen, verdict, left, grace, time, mem, counts, file, exit>>

Print == /\ phase = "print" /\ counts' = n /\ phase' = "write"
         /\ UNCHANGED <<n, bad, seen, verdict, left, grace, time, mem, status, file, exit>>

\* FILE is written, and the check exits. In place, it is there before it is whole.
Store == /\ phase = "write"
         /\ IF Write = "inplace" /\ file.kind = "absent"
            THEN file' = Partial /\ UNCHANGED <<phase, exit>>
            ELSE /\ file' = IF When = "end" THEN Whole(status, counts) ELSE file
                 /\ phase' = "exited" /\ exit' = status
         /\ UNCHANGED <<n, bad, seen, verdict, left, grace, time, mem, status, counts>>

\* A signal, at any moment; a temporary file is not FILE.
Kill == /\ phase \notin {"exited", "killed"}
        /\ phase' = "killed" /\ exit' = Signalled
        /\ UNCHANGED <<n, bad, seen, verdict, left, grace, time, mem, status, counts, file>>

Work == (\E w \in Workers : Expand(w)) \/ Take \/ Finish \/ Report \/ Print \/ Store

Next == \/ Work \/ Late \/ Full \/ Tick \/ Stop(124) \/ Stop(125) \/ Kill
        \/ (phase \in {"exited", "killed"} /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

(* Guarantees *)

\* A check that ends leaves FILE whole or not at all.
WholeFile == phase \in {"exited", "killed"} => file.kind \in {"absent", "whole"}

\* A check that exits has written FILE, with its status and counts.
Agrees == phase = "exited" => file = Whole(exit, counts) /\ counts = n

\* The status is that of what happened.
Cause == /\ exit = 0 => verdict = "ok"
         /\ exit = 12 => verdict = "violated"
         /\ exit = 124 => time
         /\ exit = 125 => mem

\* A verdict reached first stands: -timeout takes a violation's status only past its grace.
Stands == /\ verdict = "ok" /\ exit # -1 => exit \in {0, Signalled}
          /\ verdict = "violated" /\ exit = 124 => grace = 0

StatusOnce == [][exit # -1 => exit' = exit]_vars

Ends == <>(phase \in {"exited", "killed"})

\* Hunted to show that a violation's status is reached.
Never == exit # 12

====
