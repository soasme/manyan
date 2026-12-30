------------------------------ MODULE EndMachine ------------------------------
(***************************************************************************)
(* Manyan 0.37.0: how a check ends. Brief Scenario 6; Priority Question 6; *)
(* MC-12, MC-13. Category A/B: asynchronous events (manyan_cancel from     *)
(* another thread, the limit thread's flag, signals) against one flag and *)
(* one cleanup path. The host is the process that calls manyan_check (a   *)
(* library host, or the CLI's main).                                       *)
(*                                                                         *)
(* host: "idle" (no check runs), "entered" (manyan_check entered, before   *)
(* reset_check clears the flags, C:54279/53283-53291), "running",          *)
(* "paused" (TLCSet("pause") in getchar, C:16797-16805), "reported"        *)
(* (report_success printed the verdict and cleared limit_hit, C:54302,     *)
(* check_posts still to run, C:22344), "finished" (manyan_check returned), *)
(* "dead" (the process ended).                                             *)
(* "C:n" is manyan.c line n at 7f5bcfa80.                                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    DocStatuses      \* the exit statuses of docs/manual.md (Exit statuses, line 570) and TLC's

VARIABLES
    host,            \* where the host is
    cancelled,       \* the atomic flag of manyan_cancel (C:53204-53207)
    lhit,            \* limit_hit: "none", "cancel", "timeout"
    status,          \* the exit status, or "none"
    verdict,         \* the verdict printed: "none", "ok" ('No error has been found')
    kids,            \* a child of the check (forked worker, cc, gzip) is alive
    files,           \* the run directory and scratch files exist
    ckfile,          \* the last checkpoint exists
    cwhere,          \* where manyan_cancel was called: the set of host places it hit
    endPath          \* "none", "normal" (stop_workers, dist_stop, dump_close C:53849-53854), "stop" (stop(), no dist_stop, C:54288-54292)

endVars == <<host, cancelled, lhit, status, verdict, kids, files, ckfile, cwhere, endPath>>

EndInit ==
    /\ host = "idle" /\ cancelled = FALSE /\ lhit = "none" /\ status = "none" /\ verdict = "none"
    /\ kids = FALSE /\ files = FALSE /\ ckfile = FALSE /\ cwhere = {} /\ endPath = "none"

\* manyan_cancel stores cancelled and limit_hit unconditionally, from any thread, at any time (C:53204-53207)
Cancel ==
    /\ host \in {"idle", "entered", "running", "paused", "reported"}
    /\ cancelled' = TRUE /\ lhit' = "cancel"
    /\ cwhere' = cwhere \cup {host}
    /\ UNCHANGED <<host, status, verdict, kids, files, ckfile, endPath>>

\* a library host builds values: chunk_for polls limit_hit (C:341) and stop() with no quit ends the process (D-29)
HostPollIdle ==
    /\ host = "idle" /\ lhit # "none"
    /\ host' = "dead" /\ status' = "130"
    /\ UNCHANGED <<cancelled, lhit, verdict, kids, files, ckfile, cwhere, endPath>>

CheckEnter ==
    /\ host = "idle" /\ status = "none"
    /\ host' = "entered"
    /\ UNCHANGED <<cancelled, lhit, status, verdict, kids, files, ckfile, cwhere, endPath>>

\* reset_check, after jit_abandon, dist_stop and free_check, zeroes cancelled and limit_hit (C:53283-53291, D-30)
ResetCheck ==
    /\ host = "entered"
    /\ host' = "running" /\ cancelled' = FALSE /\ lhit' = "none"
    /\ kids' = TRUE /\ files' = TRUE
    /\ UNCHANGED <<status, verdict, ckfile, cwhere, endPath>>

\* limit_poll at a poll site (about 45 sites): stop(), the check ends by the stop path (C:54288-54292)
Poll ==
    /\ host = "running" /\ lhit # "none"
    /\ host' = "finished" /\ status' = IF lhit = "cancel" THEN "130" ELSE "124"
    /\ kids' = FALSE /\ files' = FALSE /\ endPath' = "stop"
    /\ ckfile' = TRUE        \* leave_run keeps the checkpoint on 255/124/125/130 (C:20649)
    /\ UNCHANGED <<cancelled, lhit, verdict, cwhere>>

\* -timeout and -memory: the limit thread sets the flag (C:53209-53215)
Timeout ==
    /\ host \in {"running", "paused"} /\ lhit = "none"
    /\ lhit' = "timeout"
    /\ UNCHANGED <<host, cancelled, status, verdict, kids, files, ckfile, cwhere, endPath>>

\* TLCSet("pause", TRUE) in the search: puts "Press enter" and blocks in getchar (C:16797-16805, D-38)
Pause ==
    /\ host = "running"
    /\ host' = "paused"
    /\ UNCHANGED <<cancelled, lhit, status, verdict, kids, files, ckfile, cwhere, endPath>>
StdinByte ==
    /\ host = "paused"
    /\ host' = "running"
    /\ UNCHANGED <<cancelled, lhit, status, verdict, kids, files, ckfile, cwhere, endPath>>

\* the search ends without error: report_success prints the verdict and clears limit_hit (C:54302)
ReportSuccess ==
    /\ host = "running"
    /\ host' = "reported" /\ verdict' = "ok" /\ lhit' = "none"
    /\ UNCHANGED <<cancelled, status, kids, files, ckfile, cwhere, endPath>>

\* check_posts polls again after the verdict (C:22344): a limit set meanwhile ends the check (D-33)
PollAfterReport ==
    /\ host = "reported" /\ lhit # "none"
    /\ host' = "finished" /\ status' = "130"
    /\ kids' = FALSE /\ files' = FALSE /\ endPath' = "stop"
    /\ UNCHANGED <<cancelled, lhit, verdict, ckfile, cwhere>>

\* the normal end: stop_workers, dist_stop, dump_close; the run directory is removed (C:53849-53854)
NormalEnd ==
    /\ host = "reported" /\ lhit = "none"
    /\ host' = "finished" /\ status' = "ok"
    /\ kids' = FALSE /\ files' = FALSE /\ endPath' = "normal"
    /\ UNCHANGED <<cancelled, lhit, verdict, ckfile, cwhere>>

\* a check that ends in an error: the same stop path, with the status of its error
ErrorEnd ==
    /\ host = "running"
    /\ host' = "finished" /\ status' = "12" /\ endPath' = "normal"
    /\ kids' = FALSE /\ files' = FALSE
    /\ UNCHANGED <<cancelled, lhit, verdict, ckfile, cwhere>>

-----------------------------------------------------------------------------
(* ---- signals (catch_ends C:31778, ended_by C:31756-31776) ---- *)

\* SIGINT, SIGTERM, SIGHUP: ended_by kills the workers, removes the run files (not the checkpoint), re-raises
SignalEnds ==
    /\ host \in {"running", "paused", "reported"}
    /\ host' = "dead" /\ status' = "143"
    /\ kids' = FALSE /\ files' = FALSE
    /\ UNCHANGED <<cancelled, lhit, verdict, ckfile, cwhere, endPath>>

\* SIGPIPE is not handled in the search: the process dies by it (exit 141), its files stay (D-31)
SigPipe ==
    /\ host \in {"running", "paused", "reported"}
    /\ host' = "dead" /\ status' = "141"
    /\ kids' = FALSE   \* the workers see EOF on their pipe and exit
    /\ UNCHANGED <<cancelled, lhit, verdict, files, ckfile, cwhere, endPath>>

\* SIGBUS on a full -metadir disk: run_disk_full removes the files and _exit(255) (C:20518)
SigBus ==
    /\ host = "running"
    /\ host' = "dead" /\ status' = "255"
    /\ kids' = FALSE /\ files' = FALSE /\ ckfile' = TRUE
    /\ UNCHANGED <<cancelled, lhit, verdict, cwhere, endPath>>

EndExited == host \in {"dead", "finished"} /\ UNCHANGED endVars

EndReact == CheckEnter \/ ResetCheck \/ Poll \/ Pause \/ StdinByte \/ ReportSuccess \/ PollAfterReport \/ NormalEnd
            \/ ErrorEnd \/ HostPollIdle \/ EndExited
EndFaults == Cancel \/ Timeout \/ SignalEnds \/ SigPipe \/ SigBus

-----------------------------------------------------------------------------
(* ---- invariants (brief section 5) ---- *)

\* a cancel while no check runs does nothing: the host is not ended by it, and no later check is (D-29)
CancelNoopWhenIdle == ~("idle" \in cwhere /\ status = "130")
\* a cancel that reached a running check ends it with 130 and is never lost (D-30)
CancelNotLost == (host = "finished" /\ ("running" \in cwhere \/ "entered" \in cwhere)) => status \in {"130", "12"}
\* a verdict of success is not followed by a cancelled status (D-33)
OneVerdict == ~(verdict = "ok" /\ status = "130")
\* nothing is left when the process ends by any path
NothingLeft == host \in {"dead", "finished"} => ~kids /\ ~files
\* the exit status is one of the documented
StatusDocumented == status \in DocStatuses \cup {"none"}
EndTypeOK == /\ host \in {"idle", "entered", "running", "paused", "reported", "finished", "dead"}
             /\ lhit \in {"none", "cancel", "timeout"}
\* a limit or a cancel that arrives while the check runs is served: the check leaves "running" (D-38 when it pauses)
Cancellable == [](host \in {"running", "paused"} /\ lhit # "none" => <>(host \notin {"running", "paused"}))
\* premise of Cancellable: a limit can arrive while the host is paused
NoPauseWithLimit == ~(host = "paused" /\ lhit # "none")
EndFair == WF_endVars(Poll) /\ WF_endVars(ReportSuccess) /\ WF_endVars(NormalEnd) /\ WF_endVars(ErrorEnd) /\ WF_endVars(CheckEnter) /\ WF_endVars(ResetCheck) /\ WF_endVars(PollAfterReport)
================================================================================
