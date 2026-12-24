--------------------------------- MODULE MC ---------------------------------
(***************************************************************************)
(* Model checking wrapper for base.tla.  Fault and environment actions are *)
(* bounded by counters in `faults`; the reactive steps of the search, the  *)
(* workers and the coordinator are not.  Each cfg picks a Focus and a set  *)
(* of finite inputs defined below.                                         *)
(***************************************************************************)
EXTENDS base

CONSTANTS
    CrashLimit,      \* part: workers that die
    GiveBackLimit,   \* part: batches given back (results full)
    GiveUpLimit,     \* part: states a process gives up on (results room, worker_cannot, ...)
    JitLimit,        \* part: JIT builds cc finishes
    SilentLimit,     \* dist: workers that go silent
    LeaveLimit,      \* dist: workers that leave
    DGiveBackLimit,  \* dist: DONE replies with a state given back
    DCkptLimit,      \* dist: checkpoints written after a batch
    DKillLimit,      \* dist: coordinator kills (each followed by at most one -recover)
    RKillLimit,      \* run: kills
    RCkptLimit,      \* run: checkpoints that come due
    RFailLimit,      \* run: checkpoint writes that fail
    RErrLimit        \* run: other error ends

VARIABLE faults
mcvars == <<vars, faults>>

Faults0 == [crash |-> 0, gb |-> 0, gu |-> 0, jit |-> 0, silent |-> 0, leave |-> 0,
            dgb |-> 0, dck |-> 0, dkill |-> 0, rkill |-> 0, rck |-> 0, rfail |-> 0, rerr |-> 0]
Bump(f) == faults' = [faults EXCEPT ![f] = @ + 1]

MCInit == Init /\ faults = Faults0

\* ---- part ----------------------------------------------------------------
MCWorkerCrash(w) == faults.crash < CrashLimit /\ WorkerCrash(w) /\ Bump("crash")
MCTakeGiveBack(p) == faults.gb < GiveBackLimit /\ TakeGiveBack(p) /\ Bump("gb")
MCGiveUp(p) == faults.gu < GiveUpLimit /\ GiveUp(p) /\ Bump("gu")
MCCcFinish == faults.jit < JitLimit /\ CcFinish /\ Bump("jit")

MCPartNext ==
    \/ SearchStep /\ UNCHANGED faults
    \/ \E w \in Workers : WorkerStep(w) /\ UNCHANGED faults
    \/ \E p \in Procs : MCTakeGiveBack(p) \/ MCGiveUp(p)
    \/ \E w \in Workers : MCWorkerCrash(w)
    \/ MCCcFinish

\* ---- dist ----------------------------------------------------------------
MCWorkerSilent(j) == faults.silent < SilentLimit /\ WorkerSilent(j) /\ Bump("silent")
MCWorkerLeave(j) == faults.leave < LeaveLimit /\ WorkerLeave(j) /\ Bump("leave")
MCWorkerServeGiveBack(j) == faults.dgb < DGiveBackLimit /\ WorkerServeGiveBack(j) /\ Bump("dgb")
MCDistCheckpoint == faults.dck < DCkptLimit /\ DistCheckpoint /\ Bump("dck")
MCDistKill == faults.dkill < DKillLimit /\ DistKill /\ Bump("dkill")

MCDistNext ==
    \/ CoordStep /\ UNCHANGED faults
    \/ DistRecover /\ UNCHANGED faults
    \/ \E j \in DWorkers : (DWorkerStep(j) \/ JoinConnect(j)) /\ UNCHANGED faults
    \/ \E j \in DWorkers : MCWorkerSilent(j) \/ MCWorkerLeave(j) \/ MCWorkerServeGiveBack(j)
    \/ MCDistCheckpoint
    \/ MCDistKill

\* ---- run -----------------------------------------------------------------
MCRunKill == faults.rkill < RKillLimit /\ RunKill /\ Bump("rkill")
MCRunCkptOpen == faults.rck < RCkptLimit /\ RunCkptOpen /\ Bump("rck")
MCRunCkptFail == faults.rfail < RFailLimit /\ RunCkptFail /\ Bump("rfail")
MCRunErrorEnd == faults.rerr < RErrLimit /\ RunErrorEnd /\ Bump("rerr")

MCRunNext ==
    \/ RunStep /\ UNCHANGED faults
    \/ RunRecover /\ UNCHANGED faults
    \/ MCRunKill \/ MCRunCkptOpen \/ MCRunCkptFail \/ MCRunErrorEnd

MCNext ==
    \/ Focus = "part" /\ MCPartNext /\ UNCHANGED <<distVars, runVars>>
    \/ Focus = "dist" /\ MCDistNext /\ UNCHANGED <<partVars, runVars>>
    \/ Focus = "run"  /\ MCRunNext  /\ UNCHANGED <<partVars, distVars>>

\* A check that ended stays ended: with these, deadlock checking reports a
\* process that waits forever on a spin loop or a pipe (D-1) as a deadlock.
Ended ==
    \/ Focus = "part" /\ sp = "finished"
    \/ Focus = "dist" /\ (dph = "done" \/ (dph = "killed" /\ dck = NoDck))
    \/ Focus = "run"  /\ rproc \in {"ok", "err", "killed"}
MCEnded == Ended /\ UNCHANGED mcvars

MCSpec == MCInit /\ [][MCNext \/ MCEnded]_mcvars

\* No SYMMETRY: the search reads the workers in index order (C:27886) and
\* the coordinator scans its slots in order, so they are not symmetric.
\* The counters are left out of the view: two states that differ only in
\* the faults used so far behave alike but for how many more may come.

-----------------------------------------------------------------------------
\* Fairness (liveness cfgs only).  Each process is scheduled by the OS: a
\* live worker that can step keeps stepping (its loop in worker_main
\* C:27745-27756), and so does the search (search() runs to its end); the
\* coordinator's poll loop runs while the check does (C:28321-28333), as
\* does each joined worker's dist_serve loop (C:28508-28536).  No fairness
\* on a fault, a join, or cc finishing.
PartOnly(A) == A /\ UNCHANGED <<faults, distVars, runVars>>
DistOnly(A) == A /\ UNCHANGED <<faults, partVars, runVars>>
PartFairness ==
    /\ WF_mcvars(PartOnly(SearchStep))
    /\ \A w \in Workers : WF_mcvars(PartOnly(WorkerStep(w)))
DistFairness ==
    /\ WF_mcvars(DistOnly(CoordStep))
    /\ WF_mcvars(DistOnly(DistRecover))
    /\ \A j \in DWorkers : WF_mcvars(DistOnly(DWorkerStep(j)))

LiveSpecPart == MCSpec /\ PartFairness
LiveSpecDist == MCSpec /\ DistFairness

\* Premise checks: each must be violated in its live cfg's model, or the
\* liveness result is vacuous (liveness-pattern.md).
NeverFinished == sp # "finished"
NeverStarved == ~starved
NeverJoinerWaits == ~\E j \in DWorkers : wst[j] = "conn" /\ ~InSlot(j) /\ Remaining >= 2 /\ DistActive
NeverActive == ~DistActive

-----------------------------------------------------------------------------
\* ---- finite inputs -------------------------------------------------------
\* Part: levels of 3 states over fingerprints {1, 2}, as MCWorkers.tla,
\* each state with no successor, one, or two in either order; a known
\* fingerprint or not; a bad one or not; an error state or not.
Lists == {<<>>, <<1>>, <<1, 2>>, <<2, 1>>}
CasesBase == [succ : [1..3 -> Lists], known : {{}, {2}}, bad : {{}, {1}},
              error : {{}, {2}}, jitDiff : {{}}]
\* Scenario 1, claims and takeover: every state reaches a new fingerprint,
\* so claims are contended; one fingerprint may be bad.
CasesClaims == [succ : [1..3 -> {<<1>>, <<1, 2>>, <<2, 1>>}], known : {{}},
                bad : {{}, {2}}, error : {{}}, jitDiff : {{}}]
\* D-4: an error state in the middle of a level, batches after it.
CasesStop == [succ : [1..3 -> {<<1>>, <<2>>}], known : {{}}, bad : {{}},
              error : {{2}}, jitDiff : {{}}]
\* Parts: four states, each with one or two successors.
CasesParts == [succ : [1..4 -> {<<1>>, <<2, 1>>, <<3>>}], known : {{}}, bad : {{}},
               error : {{}}, jitDiff : {{}}]
\* Starved claims: six states, each reaching fingerprint 1 or 2.
CasesStarve == [succ : [1..6 -> {<<1>>, <<2>>}], known : {{}}, bad : {{}},
                error : {{}}, jitDiff : {{}}]
\* Their liveness check: two of them, fingerprints alternating or in blocks.
CasesStarveLive == {[succ |-> s, known |-> {}, bad |-> {}, error |-> {}, jitDiff |-> {}] :
                    s \in {<< <<1>>, <<2>>, <<1>>, <<2>>, <<1>>, <<2>> >>,
                           << <<1>>, <<1>>, <<1>>, <<2>>, <<2>>, <<2>> >>}}
\* Scenario 6: a set that spills: known fingerprints fill the table.
CasesSpill == [succ : [1..4 -> {<<1>>, <<2>>, <<3>>}], known : {{1}, {1, 2}}, bad : {{}},
               error : {{}}, jitDiff : {{}}]
\* Scenario 7: states whose compiled expansion differs when ~JitAgrees.
CasesJit == [succ : [1..3 -> {<<1, 2>>, <<2>>}], known : {{}}, bad : {{}},
             error : {{}}, jitDiff : {{1, 2, 3}}]
\* Scenario 8: a liveness job's items.
CasesJob == [succ : [1..4 -> {<<>>, <<1>>}], known : {{}}, bad : {{}},
             error : {{}}, jitDiff : {{}}]

\* Dist: two distributed levels of two batches; the second level's states
\* reach fingerprints the first found.
DLevels2 == << << << <<1, 2>> >>, << <<2, 3>> >> >>,
               << << <<3, 4>> >>, << <<1, 4>> >> >> >>
\* Two states a batch: the per-batch filter (dist_sent) and its roll-back.
DLevelsWide == << << << <<1, 2>>, <<2, 3>> >>, << <<3, 1>>, <<4>> >> >> >>
\* Long enough for a late joiner: three batches in one level.
DLevels3 == << << << <<1>> >>, << <<2>> >>, << <<3>> >> >> >>
DInit1 == {1}

\* Run: three initial states, each with one successor; then one more level.
RParent3 == <<1, 2, 3, 4>>
=============================================================================
