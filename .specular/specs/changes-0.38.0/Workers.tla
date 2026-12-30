----------------------------- MODULE Workers -----------------------------
(*
 * Scenarios 3 and 4: the fork-based level protocol, dead or interrupted
 * workers, half-made shared slots, cancel / limits / the pause prompt.
 * manyan.c 32244-33170 (claims, workers, level), 811-830 and 21960-21985
 * (intern slots), 55543-55640 (limits), 56665-56700 (manyan_check), 17246-17252.
 *
 * S (id 0) is the search ("worker 0"); Wrk are the forked workers.  One level
 * with NB batches; every batch finds the same new state, so they race on ONE
 * claim slot `cl` (made by the CAS winner), and each interns one string `str`.
 * A process that dies leaves what it holds as it is.
 *)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    Wrk,        \* forked workers, e.g. {1, 2}  (-workers 3)
    NB,         \* batches of the level
    Restart,    \* the host's handlers are installed with SA_RESTART: read() restarts (poll never does)
    Sym,        \* SYMMETRY/VIEW: a duplicate finder takes the own() path (waits on WRITING, 32526)
    MaxSig,     \* signals the host sends during the check
    PauseOn     \* the model calls TLCSet("pause", TRUE): S can sit at the prompt (17246)

S == 0
Procs == {S} \cup Wrk

VARIABLES
    alive,       \* process exists
    pc,          \* program counter of each process
    curB,        \* batch each process works on
    nextB,       \* control->next: batches taken so far (fetch_add)
    bdone,       \* batches[b].done
    cl,          \* the claim slot: [st, own]
    str,         \* the string slot: "empty" | "writing" (-1) | "done" (id+1)
    toW, toWOpen,\* pipe S -> worker: pending "x" bytes, S's write end open
    fromW,       \* pipe worker -> S: pending bytes (write end closed with the worker)
    goSent,      \* workers S wrote "go" to
    mb, cw,      \* S's merge position (batch) and level_close position (worker)
    wStatus,     \* verdict of the check: "running" "ok" "a_worker_stopped" "cancelled" "timeout"
    eintr,       \* a signal handler ran while the process blocked in poll/read
    cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig

wkVars == <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
            eintr, cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

WkInit ==
    /\ alive = [p \in Procs |-> TRUE]
    /\ pc = [p \in Procs |-> IF p = S THEN "idle" ELSE "read_go"]
    /\ curB = [p \in Procs |-> 0] /\ nextB = 0 /\ bdone = [b \in 1..NB |-> FALSE]
    /\ cl = [st |-> "empty", own |-> -1] /\ str = "empty"
    /\ toW = [w \in Wrk |-> 0] /\ toWOpen = [w \in Wrk |-> TRUE] /\ fromW = [w \in Wrk |-> 0]
    /\ goSent = {} /\ mb = 1 /\ cw = 0 /\ wStatus = "running"
    /\ eintr = [p \in Procs |-> FALSE]
    /\ cancelState = 0 /\ limitHit = "none" /\ checkPc = "idle" /\ cancelPc = "none"
    /\ timeUp = FALSE /\ stdinReady = FALSE /\ nSig = 0

\* process p is blocked in poll or read
Blocked(p) == pc[p] \in {"close_poll", "close_read", "pause_poll", "pause_read", "read_go"}
Ended == wStatus # "running"

\* ---------------------------------------------------------------------------
\* manyan_check (56665-56700) and manyan_cancel (55559): the check's lifetime
\* ---------------------------------------------------------------------------
\* 56666: atomic_store(&cancel_state, 1) before anything, then reset_check
CheckStart ==
    /\ checkPc = "idle" /\ cancelState = 0
    /\ cancelState' = 1 /\ checkPc' = "reset"
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, limitHit, cancelPc, timeUp, stdinReady, nSig>>

\* reset_check 55645: the check's globals; limit_hit is NOT cleared (limit_reached re-derives it)
ResetCheck ==
    /\ checkPc = "reset"
    /\ checkPc' = "search" /\ pc' = [pc EXCEPT ![S] = "start"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, limitHit, cancelPc, timeUp, stdinReady, nSig>>

\* 56681: atomic_store(&cancel_state, 0) once the check has returned
CheckEnd ==
    /\ checkPc = "search" /\ Ended /\ pc[S] \in {"done", "gone"}
    /\ cancelState' = 0 /\ checkPc' = "over"
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, limitHit, cancelPc, timeUp, stdinReady, nSig>>

\* manyan_cancel from another thread, step 1: CAS(cancel_state, 1 -> 2); none if no check runs
CancelCas ==
    /\ cancelPc = "none" /\ nSig < MaxSig
    /\ nSig' = nSig + 1
    /\ IF cancelState = 1
          THEN /\ cancelState' = 2 /\ cancelPc' = "cas_done"
          ELSE UNCHANGED <<cancelState, cancelPc>>
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, limitHit, checkPc, timeUp, stdinReady>>
\* step 2: atomic_store(&limit_hit, MANYAN_CANCELLED)
CancelStore ==
    /\ cancelPc = "cas_done"
    /\ limitHit' = "cancelled" /\ cancelPc' = "none"
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, checkPc, timeUp, stdinReady, nSig>>

\* manyan_cancel from a signal handler on S's thread (documented, manyan.h:126-128): both
\* steps run before S resumes; a blocked poll/read of S returns -1 (EINTR)
SignalCancelHandler ==
    /\ nSig < MaxSig /\ alive[S]
    /\ nSig' = nSig + 1
    /\ IF cancelState = 1
          THEN /\ cancelState' = 2 /\ limitHit' = "cancelled"
          ELSE UNCHANGED <<cancelState, limitHit>>
    /\ eintr' = [eintr EXCEPT ![S] = Blocked(S)]
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   checkPc, cancelPc, timeUp, stdinReady>>

\* any other handler (SIGALRM ticker, SIGWINCH, a group signal) on a process blocked in a call
SignalPlain(p) ==
    /\ nSig < MaxSig /\ alive[p] /\ Blocked(p)
    /\ nSig' = nSig + 1 /\ eintr' = [eintr EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady>>

\* limit_thread 55569-55600 -> limit_sample 55603: cancel_state == 2 -> CANCELLED; time up -> TIMEOUT
LimitSample ==
    /\ checkPc = "search" /\ limitHit = "none"
    /\ \/ cancelState = 2 /\ limitHit' = "cancelled" /\ UNCHANGED timeUp
       \/ cancelState # 2 /\ timeUp /\ limitHit' = "timeout" /\ UNCHANGED timeUp
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, checkPc, cancelPc, stdinReady, nSig>>
\* -timeout elapses
TimeElapses ==
    /\ checkPc = "search" /\ ~timeUp
    /\ timeUp' = TRUE
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, limitHit, checkPc, cancelPc, stdinReady, nSig>>

\* limit_poll -> limit_reached 55619: limit_hit := 0, re-sampled; a hit ends the check
\* (a stale limit_hit finds cancel_state != 2 and is dropped).  Used by S's polling loops.
LimitPollOutcome ==
    LET hit == IF limitHit = "none" THEN "none"
               ELSE IF cancelState = 2 THEN "cancelled"
               ELSE IF timeUp THEN "timeout" ELSE "none"
    IN [hit |-> hit]

\* ---------------------------------------------------------------------------
\* workers_alive (32500): S reaps; a worker looks at its parent
\* ---------------------------------------------------------------------------
\* S: limit_poll() first, then waitpid(WNOHANG) of each worker: one gone -> "a worker stopped"
\* limit_poll() is called all through S's work (evaluation, the own batch, the code after the level), not only in the wait
\* loops: a limit_hit left by a cancel or the clock (a handler's cancel the search did not look at before its level ended) ends
\* the check where S is, with the verdict of the limit (limit_reached 55619)
SLimitPoll ==
    /\ alive[S] /\ pc[S] \notin {"gone", "idle"} /\ checkPc = "search" /\ limitHit # "none"
    /\ LET o == LimitPollOutcome IN
       IF o.hit # "none"
          THEN /\ wStatus' = o.hit /\ pc' = [pc EXCEPT ![S] = "gone"]
          ELSE UNCHANGED <<wStatus, pc>>
    /\ limitHit' = "none"
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, eintr,
                   cancelState, checkPc, cancelPc, timeUp, stdinReady, nSig>>
SWorkersAlive(p, resume) ==
    \* generic step of S in a wait loop at pc p: resume is where it goes when nothing happened
    /\ pc[S] = p /\ alive[S] /\ ~Ended
    /\ LET o == LimitPollOutcome IN
       IF o.hit # "none"
          THEN /\ wStatus' = o.hit /\ pc' = [pc EXCEPT ![S] = "gone"] /\ limitHit' = "none"
          ELSE IF \E w \in Wrk : ~alive[w]
                  THEN /\ wStatus' = "a_worker_stopped" /\ pc' = [pc EXCEPT ![S] = "gone"]
                       /\ limitHit' = IF limitHit # "none" THEN "none" ELSE limitHit
                  ELSE /\ pc' = [pc EXCEPT ![S] = resume] /\ UNCHANGED <<wStatus>>
                       /\ limitHit' = IF limitHit # "none" THEN "none" ELSE limitHit
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, eintr,
                   cancelState, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* worker p: getppid() != search_pid -> _exit(1) (8b63b9771); else it waits on
WWorkersAlive(p, resume) ==
    /\ p \in Wrk /\ pc[p] = resume /\ alive[p]
    /\ IF ~alive[S]
          THEN /\ alive' = [alive EXCEPT ![p] = FALSE] /\ pc' = [pc EXCEPT ![p] = "gone"]
          ELSE UNCHANGED <<alive, pc>>
    /\ UNCHANGED <<curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* ---------------------------------------------------------------------------
\* S: run_level 33022-33094, merge_level 33107, level_close 32998
\* ---------------------------------------------------------------------------
\* 33051 workers_alive(); 33054 own_batch = fetch_add(next); pause prompt may come first
SStart ==
    /\ pc[S] = "start" /\ alive[S] /\ ~Ended
    /\ nextB' = IF \E w \in Wrk : ~alive[w] THEN nextB ELSE nextB + 1
    /\ curB' = [curB EXCEPT ![S] = IF \E w \in Wrk : ~alive[w] THEN curB[S] ELSE nextB + 1]
    /\ pc' = [pc EXCEPT ![S] = IF \E w \in Wrk : ~alive[w] THEN "gone" ELSE "go"]
    /\ wStatus' = IF \E w \in Wrk : ~alive[w] THEN "a_worker_stopped" ELSE wStatus
    /\ UNCHANGED <<alive, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, eintr, cancelState,
                   limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* 17246-17252 n_tlcset: TLCSet("pause", TRUE) in the search's own batch
PauseEnter ==
    /\ PauseOn /\ pc[S] = "start" /\ alive[S] /\ ~Ended
    /\ pc' = [pc EXCEPT ![S] = "pause_poll"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* poll(stdin, 100) returns > 0: the user pressed Enter
PausePollReady ==
    /\ pc[S] = "pause_poll" /\ stdinReady
    /\ pc' = [pc EXCEPT ![S] = "pause_read"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* poll returns 0 (100 ms): limit_poll() (the loop `while (!poll(..)) limit_poll();`)
PausePollTimeout ==
    /\ pc[S] = "pause_poll" /\ ~stdinReady /\ ~eintr[S] /\ alive[S]
    /\ LET o == LimitPollOutcome IN
       IF o.hit # "none"
          THEN /\ wStatus' = o.hit /\ pc' = [pc EXCEPT ![S] = "gone"] /\ limitHit' = "none"
          ELSE /\ UNCHANGED <<wStatus, pc>> /\ limitHit' = IF limitHit # "none" THEN "none" ELSE limitHit
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, eintr,
                   cancelState, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* poll returns -1 (EINTR, even with SA_RESTART): `!poll` is false, the loop ends and read(0)
\* blocks with no limit_poll (D-11)
PausePollEINTR ==
    /\ pc[S] = "pause_poll" /\ eintr[S]
    /\ pc' = [pc EXCEPT ![S] = "pause_read"] /\ eintr' = [eintr EXCEPT ![S] = FALSE]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* read(0, &enter, 1): a byte is there, or a second EINTR (no SA_RESTART) returns -1: ignored
PauseRead ==
    /\ pc[S] = "pause_read" /\ alive[S]
    /\ \/ stdinReady /\ stdinReady' = FALSE /\ UNCHANGED eintr
       \/ eintr[S] /\ ~Restart /\ eintr' = [eintr EXCEPT ![S] = FALSE] /\ UNCHANGED stdinReady
    /\ pc' = [pc EXCEPT ![S] = "start_after_pause"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, nSig>>
\* the user presses Enter (environment)
StdinEnter ==
    /\ ~stdinReady /\ checkPc = "search"
    /\ stdinReady' = TRUE
    /\ UNCHANGED <<alive, pc, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   eintr, cancelState, limitHit, checkPc, cancelPc, timeUp, nSig>>
SStartAfterPause ==
    /\ pc[S] = "start_after_pause"
    /\ nextB' = IF \E w \in Wrk : ~alive[w] THEN nextB ELSE nextB + 1
    /\ curB' = [curB EXCEPT ![S] = IF \E w \in Wrk : ~alive[w] THEN curB[S] ELSE nextB + 1]
    /\ pc' = [pc EXCEPT ![S] = IF \E w \in Wrk : ~alive[w] THEN "gone" ELSE "go"]
    /\ wStatus' = IF \E w \in Wrk : ~alive[w] THEN "a_worker_stopped" ELSE wStatus
    /\ UNCHANGED <<alive, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, eintr, cancelState,
                   limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* 33062: worker_go(i): write "x" (a dead worker's pipe: EPIPE -> "a worker stopped")
SGo(w) ==
    /\ pc[S] = "go" /\ alive[S] /\ w \notin goSent
    /\ IF alive[w]
          THEN /\ toW' = [toW EXCEPT ![w] = @ + 1] /\ goSent' = goSent \cup {w}
               /\ UNCHANGED <<wStatus, pc>>
          ELSE /\ wStatus' = "a_worker_stopped" /\ pc' = [pc EXCEPT ![S] = "gone"]
               /\ UNCHANGED <<toW, goSent>>
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toWOpen, fromW, mb, cw, eintr, cancelState,
                   limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* 33069 steal_batch(own_batch): the search runs its batch like a worker
SRunOwn ==
    /\ pc[S] = "go" /\ goSent = Wrk /\ alive[S]
    /\ pc' = [pc EXCEPT ![S] = "intern"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* 33108-33111 merge_level: `while (!done) if (!steal_batch(-1)) sched_yield(), workers_alive();`
SMergeWait ==
    /\ pc[S] = "merge_wait" /\ alive[S] /\ ~Ended
    /\ IF bdone[mb]
          THEN /\ pc' = [pc EXCEPT ![S] = "merge_chk"] /\ UNCHANGED <<nextB, curB>>
          ELSE IF nextB < NB
                  THEN /\ nextB' = nextB + 1 /\ curB' = [curB EXCEPT ![S] = nextB + 1]   \* steal_batch(-1)
                       /\ pc' = [pc EXCEPT ![S] = "intern"]
                  ELSE /\ pc' = [pc EXCEPT ![S] = "merge_yield"] /\ nextB' = nextB + 1 /\ UNCHANGED curB
    /\ UNCHANGED <<alive, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr, cancelState,
                   limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* sched_yield(), workers_alive()
SMergeYield == SWorkersAlive("merge_yield", "merge_wait")
\* 32917-32927 mergeable: `while (claim is CLAIMED or WRITING) sched_yield(), workers_alive()`
SMergeable ==
    /\ pc[S] = "merge_chk" /\ alive[S] /\ ~Ended
    /\ IF cl.st \in {"claimed", "writing"}
          THEN /\ pc' = [pc EXCEPT ![S] = "mergeable_yield"] /\ mb' = mb /\ cw' = cw
          ELSE IF mb = NB THEN /\ pc' = [pc EXCEPT ![S] = "close_poll"] /\ mb' = mb /\ cw' = 1
               ELSE /\ pc' = [pc EXCEPT ![S] = "merge_wait"] /\ mb' = mb + 1 /\ cw' = cw
    /\ nextB' = IF cl.st \notin {"claimed", "writing"} /\ mb = NB THEN NB ELSE nextB
    /\ UNCHANGED <<alive, curB, bdone, cl, str, toW, toWOpen, fromW, goSent, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
SMergeableYield == SWorkersAlive("mergeable_yield", "merge_chk")

\* 33007 level_tallied / an error reported in a level: level_close() at once, the workers
\* told to stop (next := nbatches, 32999); a worker may be inside a batch, even spinning
\* on a claim or slot a dead sibling left
SReportInLevel ==
    /\ pc[S] \in {"merge_wait", "merge_chk"} /\ alive[S] /\ ~Ended
    /\ nextB' = NB /\ pc' = [pc EXCEPT ![S] = "close_poll"] /\ cw' = 1
    /\ UNCHANGED <<alive, curB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* level_close 32998-33007 -> worker_said 32989-32995: poll(from_worker, 100) in a loop
\* `while (!poll(..)) workers_alive();`, then read(1)
Wk(i) == CHOOSE w \in Wrk : Cardinality({x \in Wrk : x < w}) = i - 1   \* worker i of the level_close loop
SClosePollReady ==
    /\ pc[S] = "close_poll" /\ cw >= 1 /\ cw <= Cardinality(Wrk) /\ (fromW[Wk(cw)] > 0 \/ ~alive[Wk(cw)])
    /\ pc' = [pc EXCEPT ![S] = "close_read"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* poll returns 0 (timeout): workers_alive(), then poll again
SClosePollTimeout ==
    /\ pc[S] = "close_poll" /\ cw >= 1 /\ cw <= Cardinality(Wrk) /\ fromW[Wk(cw)] = 0 /\ ~eintr[S]
    /\ SWorkersAlive("close_poll", "close_poll")
\* poll returns -1 (EINTR): `!poll(..)` is false: the loop exits into read() with neither
\* workers_alive() nor limit_poll() (D-12)
SClosePollEINTR ==
    /\ pc[S] = "close_poll" /\ eintr[S]
    /\ pc' = [pc EXCEPT ![S] = "close_read"] /\ eintr' = [eintr EXCEPT ![S] = FALSE]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* read(...) == 1: the worker's byte; EOF (the worker died: its write end closes): 0; EINTR: -1
SCloseRead ==
    /\ pc[S] = "close_read" /\ alive[S]
    /\ LET w == Wk(cw) IN
       \/ /\ fromW[w] > 0
          /\ fromW' = [fromW EXCEPT ![w] = @ - 1]
          /\ IF cw = Cardinality(Wrk)
                THEN pc' = [pc EXCEPT ![S] = "done"] /\ wStatus' = "ok" /\ cw' = cw
                ELSE pc' = [pc EXCEPT ![S] = "close_poll"] /\ cw' = cw + 1 /\ UNCHANGED wStatus
          /\ UNCHANGED eintr
       \/ /\ fromW[w] = 0 /\ ~alive[w]                     \* EOF: worker_said returns 0
          /\ wStatus' = "a_worker_stopped" /\ pc' = [pc EXCEPT ![S] = "gone"]
          /\ UNCHANGED <<fromW, cw, eintr>>
       \/ /\ fromW[w] = 0 /\ eintr[S] /\ ~Restart        \* -1: `read(...) == 1` false
          /\ wStatus' = "a_worker_stopped" /\ pc' = [pc EXCEPT ![S] = "gone"]
          /\ eintr' = [eintr EXCEPT ![S] = FALSE] /\ UNCHANGED <<fromW, cw>>
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, goSent, mb, cancelState, limitHit,
                   checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* the check ends: stop_workers closes every to_worker (32885); the workers see EOF
SStopWorkers ==
    /\ pc[S] \in {"done", "gone"} /\ \E w \in Wrk : toWOpen[w]
    /\ toWOpen' = [w \in Wrk |-> FALSE] /\ nextB' = NB
    /\ UNCHANGED <<alive, pc, curB, bdone, cl, str, toW, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* ---------------------------------------------------------------------------
\* A batch (run_batch 32697): intern, claim, settle, done -- by S or a worker
\* ---------------------------------------------------------------------------
\* 811-830 intern_shared: slot 0 -> -1 (CAS), the writer then stores id+1; the others
\* `while (e < 0) workers_alive(), reload`
InternCas(p) ==
    /\ pc[p] = "intern" /\ alive[p]
    /\ IF str = "empty" THEN /\ str' = "writing" /\ pc' = [pc EXCEPT ![p] = "intern_store"]
       ELSE IF str = "writing" THEN /\ pc' = [pc EXCEPT ![p] = "intern_wait"] /\ UNCHANGED str
       ELSE /\ pc' = [pc EXCEPT ![p] = "claim"] /\ UNCHANGED str
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
InternStore(p) ==
    /\ pc[p] = "intern_store" /\ alive[p]
    /\ str' = "done" /\ pc' = [pc EXCEPT ![p] = "claim"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
InternWaitStep(p) ==       \* the reload: leave when the writer finished, else workers_alive()
    /\ pc[p] = "intern_wait" /\ alive[p] /\ str = "done"
    /\ pc' = [pc EXCEPT ![p] = "claim"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* 32428-32450 claim(): CAS key 0 -> fp; the winner `made` the claim (CLAIMED, its own rank)
ClaimCas(p) ==
    /\ pc[p] = "claim" /\ alive[p]
    /\ IF cl.st = "empty"
          THEN /\ cl' = [st |-> "claimed", own |-> p] /\ pc' = [pc EXCEPT ![p] = "settle"]
          ELSE /\ pc' = [pc EXCEPT ![p] = IF Sym THEN "own" ELSE "bdone"] /\ UNCHANGED cl
    /\ UNCHANGED <<alive, curB, nextB, bdone, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* a batch with no new state to claim: its states' successors are in the fingerprint set already (the search merged an earlier batch, whose
\* states it added, and steals this one: worker_emit's fp_find finds them, 32586), or an error in the state before its successor
ClaimSkip(p) ==
    /\ pc[p] = "claim" /\ alive[p]
    /\ pc' = [pc EXCEPT ![p] = "bdone"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* 32453 settle(): CAS CLAIMED -> WRITING (the encoding is then copied)
SettleCas(p) ==
    /\ pc[p] = "settle" /\ alive[p] /\ cl.st = "claimed" /\ cl.own = p
    /\ cl' = [cl EXCEPT !.st = "writing"] /\ pc' = [pc EXCEPT ![p] = "store"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* 32494 atomic_store(&c->owner, owner(SETTLED)) after the memcpy
SettleStore(p) ==
    /\ pc[p] = "store" /\ alive[p]
    /\ cl' = [cl EXCEPT !.st = "settled"] /\ pc' = [pc EXCEPT ![p] = "bdone"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* 32526 own(): waits while WRITING (workers_alive), else done with the claim
OwnStep(p) ==
    /\ pc[p] = "own" /\ alive[p] /\ cl.st # "writing"
    /\ pc' = [pc EXCEPT ![p] = "bdone"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* 32713 atomic_store(&batches[b].done, 1) (seq_cst), separate from the "x" write
BatchDone(p) ==
    /\ pc[p] = "bdone" /\ alive[p]
    /\ bdone' = [bdone EXCEPT ![curB[p]] = TRUE]
    /\ pc' = [pc EXCEPT ![p] = IF p = S THEN "merge_wait" ELSE "take"]
    /\ UNCHANGED <<alive, curB, nextB, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* ---------------------------------------------------------------------------
\* worker_main 32781-32800
\* ---------------------------------------------------------------------------
\* `while (read(to_worker[id][0], &c, 1) == 1)`: a byte; EOF (S closed or died): leave; -1: leave
WReadGo(w) ==
    /\ w \in Wrk /\ pc[w] = "read_go" /\ alive[w]
    /\ \/ /\ toW[w] > 0 /\ toW' = [toW EXCEPT ![w] = @ - 1]
          /\ pc' = [pc EXCEPT ![w] = "take"] /\ UNCHANGED <<alive, eintr>>
       \/ /\ toW[w] = 0 /\ ~toWOpen[w]                         \* EOF
          /\ alive' = [alive EXCEPT ![w] = FALSE] /\ pc' = [pc EXCEPT ![w] = "gone"] /\ UNCHANGED <<toW, eintr>>
       \/ /\ toW[w] = 0 /\ eintr[w] /\ ~Restart                 \* -1 (process-group signal): the loop ends
          /\ alive' = [alive EXCEPT ![w] = FALSE] /\ pc' = [pc EXCEPT ![w] = "gone"]
          /\ eintr' = [eintr EXCEPT ![w] = FALSE] /\ UNCHANGED toW
    /\ UNCHANGED <<curB, nextB, bdone, cl, str, toWOpen, fromW, goSent, mb, cw, wStatus, cancelState,
                   limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* `while (expand_batch())`: run_batch(fetch_add(next)): a batch, or none
WTake(w) ==
    /\ w \in Wrk /\ pc[w] = "take" /\ alive[w]
    /\ nextB' = nextB + 1
    /\ IF nextB < NB THEN /\ curB' = [curB EXCEPT ![w] = nextB + 1] /\ pc' = [pc EXCEPT ![w] = "intern"]
       ELSE /\ pc' = [pc EXCEPT ![w] = "send_x"] /\ UNCHANGED curB
    /\ UNCHANGED <<alive, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* tallies_out(), then the "x": the level is done (a closed pipe: the write fails, ignored)
WSendX(w) ==
    /\ w \in Wrk /\ pc[w] = "send_x" /\ alive[w]
    /\ fromW' = [fromW EXCEPT ![w] = @ + 1] /\ pc' = [pc EXCEPT ![w] = "read_go"]
    /\ UNCHANGED <<alive, curB, nextB, bdone, cl, str, toW, toWOpen, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

\* ---------------------------------------------------------------------------
\* Faults
\* ---------------------------------------------------------------------------
\* SIGKILL, OOM kill, exit(): at any pc; claims, slots, batches stay as they are
WDie(w) ==
    /\ alive[w] /\ pc[w] # "gone"
    /\ alive' = [alive EXCEPT ![w] = FALSE] /\ pc' = [pc EXCEPT ![w] = "gone"]
    /\ UNCHANGED <<curB, nextB, bdone, cl, str, toW, toWOpen, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>
\* the search is killed: its pipe ends close
SDie ==
    /\ alive[S] /\ pc[S] # "gone"
    /\ alive' = [alive EXCEPT ![S] = FALSE] /\ pc' = [pc EXCEPT ![S] = "gone"]
    /\ toWOpen' = [w \in Wrk |-> FALSE]
    /\ UNCHANGED <<curB, nextB, bdone, cl, str, toW, fromW, goSent, mb, cw, wStatus, eintr,
                   cancelState, limitHit, checkPc, cancelPc, timeUp, stdinReady, nSig>>

WkProc(p) ==
    \/ InternCas(p) \/ InternStore(p) \/ InternWaitStep(p) \/ ClaimCas(p) \/ SettleCas(p)
    \/ SettleStore(p) \/ OwnStep(p) \/ BatchDone(p)
    \/ (p \in Wrk /\ (WReadGo(p) \/ WTake(p) \/ WSendX(p)
                      \/ WWorkersAlive(p, "intern_wait") \/ WWorkersAlive(p, "own")))
WkSearch ==
    \/ SStart \/ SRunOwn \/ SMergeWait \/ SMergeYield \/ SMergeable \/ SMergeableYield
    \/ SClosePollReady \/ SClosePollTimeout \/ SClosePollEINTR \/ SCloseRead \/ SStopWorkers
    \/ PauseEnter \/ PausePollReady \/ PausePollTimeout \/ PausePollEINTR \/ PauseRead
    \/ SStartAfterPause \/ (\E w \in Wrk : SGo(w))
    \/ SWorkersAlive("intern_wait", "intern_wait")     \* 830: `while (e < 0) workers_alive()`
    \/ SWorkersAlive("own", "own")                      \* 32530: own() waits on WRITING
WkEnv == \/ CheckStart \/ ResetCheck \/ CheckEnd \/ LimitSample     \* the system's own steps
WkInput == StdinEnter                                           \* the user: no guarantee they press Enter
WkFault == \/ SReportInLevel \/ CancelCas \/ CancelStore \/ SignalCancelHandler \/ TimeElapses
           \/ (\E p \in Procs : SignalPlain(p)) \/ (\E w \in Wrk : WDie(w)) \/ SDie
WkNext == WkSearch \/ WkEnv \/ WkInput \/ (\E p \in Procs : WkProc(p))
WkAll == WkNext \/ WkFault

WkTypeOK ==
    /\ wStatus \in {"running", "ok", "a_worker_stopped", "cancelled", "timeout"}
    /\ cl.st \in {"empty", "claimed", "writing", "settled"}
    /\ str \in {"empty", "writing", "done"}
    /\ cancelState \in 0..2

\* a settled claim has exactly its WRITING winner behind it, once (claim ownership, brief 5)
ClaimOwnership == cl.st # "empty" => cl.own \in Procs

\* a claim goes empty -> claimed -> writing -> settled, each step by its owner and never back:
\* no merge or settle of a claim a second process overwrote (an action property)
ClaimOwnerKept ==
    [][cl' # cl =>
         \/ /\ cl.st = "empty" /\ cl'.st = "claimed"
         \/ /\ cl.st = "claimed" /\ cl'.st = "writing" /\ cl'.own = cl.own
         \/ /\ cl.st = "writing" /\ cl'.st = "settled" /\ cl'.own = cl.own]_cl

\* MC-5/MC-6, structural: the search is never blocked in the read of worker_said (no
\* workers_alive(), no limit_poll()) on a worker that is itself waiting on a slot a dead
\* sibling left; the escape is the poll loop, which EINTR leaves (D-12)
NoWaitWithoutEscape ==
    ~(/\ pc[S] = "close_read" /\ alive[S] /\ ~Ended /\ cw >= 1 /\ cw <= Cardinality(Wrk)
      /\ fromW[Wk(cw)] = 0 /\ alive[Wk(cw)] /\ pc[Wk(cw)] \in {"intern_wait", "own"}
      /\ \E x \in Wrk : ~alive[x])

\* Liveness (MC-5/MC-6, D-12): a worker dying at any pc ends the check with a message
DeadWorkerEndsCheck ==
    ((\E w \in Wrk : ~alive[w]) /\ alive[S]) ~> (wStatus # "running" \/ ~alive[S])

\* A search that dies leaves no worker behind
NoOrphans == (~alive[S]) ~> (\A w \in Wrk : ~alive[w])

\* Cancel (MC-7, D-11): a cancel that acts on a running check is eventually seen (the check ends)
CancelSeen == (cancelState = 2 /\ checkPc = "search") ~> (wStatus # "running" \/ ~alive[S])

=============================================================================
