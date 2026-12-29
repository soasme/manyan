---- MODULE Memory ----
(***************************************************************************)
(* The memory limit, as the user sees it: -memory SIZE, or on Linux the    *)
(* default of the machine's or the cgroup's memory less a margin. A       *)
(* thread samples the memory of the search and its workers; past the budget*)
(* it raises a flag, and the search, polling in each loop that may be long,*)
(* stops: the counts so far, no verdict, exit status 125, the workers      *)
(* ended and the -metadir files removed. A verdict reached first stands.   *)
(* Without the limit the kernel kills the check, with no counts.           *)
(*                                                                         *)
(* Memory is in units of 8 MB. Each tick every process may allocate up to  *)
(* Burst; the sampler runs every Period ticks, the search polls every Gap  *)
(* (a loop that does not poll is one such gap). The limit holds only while *)
(* what the processes allocate between a crossing of the budget and the    *)
(* stop fits in the margin: that bound is the design, and the manual says  *)
(* so (other processes' memory is not counted, and an allocation of more   *)
(* than the margin at once may still be killed).                           *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Limit,       \* the machine's or the cgroup's memory
          Burst, NProcs, Period, Gap

Max(a, b) == IF a > b THEN a ELSE b
Min(a, b) == IF a < b THEN a ELSE b

\* Less a sixteenth, 112 MB (14 units) at least and half at most.
Margin == Min(Max(Limit \div 16, 14), Limit \div 2)
Budget == Limit - Margin

VARIABLES mem,       \* what the check holds
          sinceSample, sincePoll,
          hit,       \* the flag the sampler raised
          phase,     \* "run", "stopping", "ended" or "killed"
          found,     \* a verdict was reached
          status,    \* the exit status: "limit", "verdict" or "killed"
          printed,   \* the counts were printed
          workers,   \* worker processes running
          files      \* -metadir files exist

vars == <<mem, sinceSample, sincePoll, hit, phase, found, status, printed, workers, files>>

Init == /\ mem = 0 /\ sinceSample = 0 /\ sincePoll = 0 /\ hit = FALSE
        /\ phase = "run" /\ found = FALSE /\ status = "none" /\ printed = FALSE
        /\ workers = NProcs - 1 /\ files = TRUE

\* One tick: each process allocates, and the kernel kills the check past the limit.
\* The sampler and the search wait out their periods.
Tick == /\ phase = "run" /\ sinceSample < Period /\ sincePoll < Gap
        /\ \E k \in 0..(NProcs * Burst) :
             /\ mem' = mem + k
             /\ IF mem + k > Limit THEN phase' = "killed" /\ status' = "killed" ELSE UNCHANGED <<phase, status>>
        /\ sinceSample' = sinceSample + 1 /\ sincePoll' = sincePoll + 1
        /\ UNCHANGED <<hit, found, printed, workers, files>>

Sample == /\ phase = "run"
          /\ sinceSample' = 0
          /\ hit' = (hit \/ mem >= Budget)
          /\ UNCHANGED <<mem, sincePoll, phase, found, status, printed, workers, files>>

\* The search reaches a verdict: it stands, whatever the memory does after.
Verdict == /\ phase = "run" /\ ~found
           /\ found' = TRUE /\ phase' = "ended" /\ status' = "verdict"
           /\ UNCHANGED <<mem, sinceSample, sincePoll, hit, printed, workers, files>>

Poll == /\ phase = "run" /\ sincePoll' = 0
        /\ IF hit THEN phase' = "stopping" ELSE UNCHANGED phase
        /\ UNCHANGED <<mem, sinceSample, hit, found, status, printed, workers, files>>

\* The stop: the counts, the workers ended, the files removed, the exit status.
Print == /\ phase = "stopping" /\ ~printed /\ printed' = TRUE
         /\ UNCHANGED <<mem, sinceSample, sincePoll, hit, phase, found, status, workers, files>>
EndWorkers == /\ phase = "stopping" /\ workers' = 0
              /\ UNCHANGED <<mem, sinceSample, sincePoll, hit, phase, found, status, printed, files>>
Clean == /\ phase = "stopping" /\ files' = FALSE
         /\ UNCHANGED <<mem, sinceSample, sincePoll, hit, phase, found, status, printed, workers>>
Exit == /\ phase = "stopping" /\ printed /\ workers = 0 /\ ~files
        /\ phase' = "ended" /\ status' = "limit"
        /\ UNCHANGED <<mem, sinceSample, sincePoll, hit, found, printed, workers, files>>

Next == Tick \/ Sample \/ Verdict \/ Poll \/ Print \/ EndWorkers \/ Clean \/ Exit
        \/ (phase \in {"ended", "killed"} /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Sample) /\ WF_vars(Poll) /\ WF_vars(Print)
        /\ WF_vars(EndWorkers) /\ WF_vars(Clean) /\ WF_vars(Exit)

(* Guarantees *)

\* The limit is exit 125 with the counts, the workers ended and the files removed, no verdict.
Stop == status = "limit" => (printed /\ workers = 0 /\ ~files /\ ~found)

\* A verdict reached first stands.
Stands == found => status = "verdict"

\* The check is not killed with no counts, while what is allocated from a crossing of
\* the budget to the stop fits in the margin.
NoKill == phase # "killed"

\* The default leaves at least half of the memory, and the example of the manual holds.
Budgets == Budget * 2 >= Limit /\ (Limit # 64 \/ Budget = 50)

\* A check that reaches the budget ends: at the limit, or with the verdict it had.
Ends == [](mem >= Budget => <>(phase \in {"ended", "killed"}))

\* The limit is reachable, and the verdict.
NeverLimit == status # "limit"

====
