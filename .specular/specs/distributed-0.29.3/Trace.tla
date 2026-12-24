-------------------------------- MODULE Trace --------------------------------
(***************************************************************************)
(* Trace validation for base.tla: Category B, per-process timeboxes.       *)
(*                                                                         *)
(* A trace is NDJSON.  Its first line is a header: the focus, the          *)
(* constants of the run (config) and the inputs the model takes from it   *)
(* (the level's successors for "part", the levels for "dist", the parents  *)
(* for "run"), already mapped to small integers by the harness            *)
(* (instrumentation-spec.md).  Every other line is one event of one        *)
(* process (tid), with a [start, end] interval on a clock all the          *)
(* processes share.  A process's events are taken in its order; two        *)
(* processes' events in either order when their intervals overlap.        *)
(***************************************************************************)
EXTENDS base, Json, IOUtils, TLC

JsonFile ==
    IF "JSON" \in DOMAIN IOEnv THEN IOEnv.JSON
    ELSE "../traces/trace.ndjson"

Raw == ndJsonDeserialize(JsonFile)
THead == Raw[1]
Events == SelectSeq(Raw, LAMBDA e : e.kind = "event")

ToSet(s) == {s[i] : i \in DOMAIN s}

\* ---- the constants, from the header ------------------------------------
TFocus == THead.focus
TConf == THead.config
TNW == TConf.NW
TB == TConf.B
TChunk == TConf.Chunk
TMaxClaims == TConf.MaxClaims
TMinClaims == TConf.MinClaims
TGrowth == TConf.Growth
TSym == TConf.Sym
TJob == TConf.Job
TFpCap == TConf.FpCap
TJitAgrees == TConf.JitAgrees
TInvSetsReg == TConf.InvSetsReg
TCases == IF TFocus = "part"
          THEN {[succ |-> THead.case.succ, known |-> ToSet(THead.case.known),
                 bad |-> ToSet(THead.case.bad), error |-> ToSet(THead.case.error),
                 jitDiff |-> ToSet(THead.case.jitDiff)]}
          ELSE {[succ |-> <<<<>>>>, known |-> {}, bad |-> {}, error |-> {}, jitDiff |-> {}]}
TNJ == IF TFocus = "dist" THEN TConf.NJ ELSE 1
TDLevels == IF TFocus = "dist" THEN THead.levels ELSE << << <<>> >> >>
TDInit == IF TFocus = "dist" THEN ToSet(THead.init) ELSE {}
TDSmall == IF TFocus = "dist" THEN ToSet(THead.small) ELSE {}
TRInit == IF TFocus = "run" THEN TConf.RInit ELSE 1
TRParent == IF TFocus = "run" THEN THead.parents ELSE <<>>
TRParallelMin == IF TFocus = "run" THEN TConf.RParallelMin ELSE 1
TREvery == IF TFocus = "run" THEN TConf.REvery ELSE 1
TRNw0 == IF TFocus = "run" THEN TConf.RNw0 ELSE 1
TRMetadir0 == IF TFocus = "run" THEN TConf.RMetadir0 ELSE FALSE
TRNwChoices == IF TFocus = "run" THEN ToSet(TConf.RNwChoices) ELSE {1}
TRMetadirChoices == IF TFocus = "run" THEN ToSet(TConf.RMetadirChoices) ELSE {FALSE}
TUnsavedField == IF TFocus = "run" THEN TConf.UnsavedField ELSE FALSE

\* ---- per-process traces (timebox) --------------------------------------
Tids == {Events[i].tid : i \in DOMAIN Events}
traces == [t \in Tids |-> SelectSeq(Events, LAMBDA e : e.tid = t)]

VARIABLE tpc                     \* each process's next event
traceVars == <<tpc>>

ThreadsWithEvents == {t \in Tids : tpc[t] <= Len(traces[t])}
Ev(t) == traces[t][tpc[t]]

\* A process may step if no other's pending event ended before its own
\* pending event began.
ViablePIDs ==
    { t \in ThreadsWithEvents :
        ~ \E t2 \in ThreadsWithEvents :
            /\ t2 # t
            /\ Ev(t2).end < Ev(t).start }

\* The process an event is of: "search" is process 0; "w<j>" worker or
\* joined worker j; "coord" the coordinator.
ProcOf(e) == e.proc

-----------------------------------------------------------------------------
\* ---- part: event -> action, with the post-state the event shows --------
NewAdded == {acc'.added[j][1] : j \in DOMAIN acc'.added} \ AddedFps(acc)

MatchPart(e) ==
    LET p == ProcOf(e) IN
    CASE e.event = "SearchSetup" ->
            /\ SearchSetup
            /\ pLo' = e.lo /\ pHi' = e.hi /\ nclaims' = e.nclaims
            /\ gen' = e.gen /\ jitLoads' = e.jitLoads /\ fGen' = e.fgen /\ fJit' = e.fjit
      [] e.event = "SearchWake" ->
            /\ SearchWake
            /\ parentStatus' = (IF e.sigpipe THEN "sigpipe" ELSE "running")
      [] e.event = "WorkerWake" -> WorkerWake(p)
      [] e.event = "Take" ->
            /\ Take(p) /\ nextB = e.b /\ bat'[p] = e.b
      [] e.event = "TakeGiveBack" ->
            /\ TakeGiveBack(p) /\ nextB = e.b
      [] e.event = "WorkerNoBatch" -> WorkerNoBatch(p)
      [] e.event = "WorkerTally" -> WorkerTally(p)
      [] e.event = "NextState" ->
            /\ NextState(p)
            /\ CASE e.what = "done"  -> done'[e.b] /\ bat[p] = e.b
                 [] e.what = "start" -> pc'[p] = "succ" /\ idx[p] = e.i
                 [] e.what = "fill"  -> idx[p] = e.i /\ cache'[e.i] # 0
      [] e.event = "SuccessorEnd" ->
            \* a state ending unclean for room or a deadlock (C:27605, 27609) is GiveUp
            /\ SuccessorEnd(p) \/ (~e.clean /\ GiveUp(p) /\ k[p] > Len(SuccOf(p, idx[p])))
            /\ idx[p] = e.i /\ results'[e.i].clean = e.clean
      [] e.event = "StateError" ->
            /\ StateError(p) /\ idx[p] = e.i
      [] e.event = "SuccessorSeen" ->
            /\ SuccessorSeen(p) /\ idx[p] = e.i /\ CurFp(p) = e.fp
      [] e.event = "SuccessorClaim" ->
            /\ SuccessorClaim(p) /\ idx[p] = e.i /\ CurFp(p) = e.fp
            /\ (~claims[e.fp].key) = e.made
            \* claimed: fetch_add's value + CLAIM_CHUNK, only when the budget was refilled
            /\ "claimed" \in DOMAIN e => claimedCnt' = e.claimed
            /\ budget'[p] = e.budget
      [] e.event = "SuccessorStarved" ->
            /\ SuccessorStarved(p) /\ idx[p] = e.i /\ CurFp(p) = e.fp
            /\ claimedCnt' = e.claimed
      [] e.event = "GiveUp" ->
            /\ GiveUp(p) /\ idx[p] = e.i
      [] e.event = "OwnReturn" ->
            /\ OwnReturn(p) /\ CurFp(p) = e.fp /\ claims[e.fp].own = e.owner
      [] e.event = "OwnTake" ->
            /\ OwnTake(p) /\ CurFp(p) = e.fp /\ claims[e.fp].own = e.owner
      [] e.event = "SettleCheck" ->
            /\ SettleCheck(p) /\ CurFp(p) = e.fp /\ okS'[p] = e.ok
      [] e.event = "SettleWriting" ->
            /\ SettleWriting(p) /\ CurFp(p) = e.fp
            /\ (claims'[e.fp].st = "writing") = e.won
      [] e.event = "SettlePublish" ->
            /\ SettlePublish(p) /\ CurFp(p) = e.fp
            /\ claims'[e.fp].st = e.st /\ claims'[e.fp].loc = e.loc
      [] e.event = "WorkerCrash" -> WorkerCrash(p)
      [] e.event = "MergeState" ->
            /\ MergeState /\ si = e.i /\ NewAdded = ToSet(e.added)
      [] e.event = "ReExpand" ->
            /\ ReExpand /\ si = e.i /\ NewAdded = ToSet(e.added)
            /\ acc'.status = e.status /\ jitLoads' = e.jitLoads
      [] e.event = "MergeAtom" -> MergeAtom /\ BatchOf(si) = e.b
      [] e.event = "MergeEnd" -> MergeEnd
      [] e.event = "SearchStop" -> SearchStop
      [] e.event = "SearchRead" ->
            /\ SearchRead /\ rdNext = e.w
            /\ (parentStatus' = "workerstopped") = e.eof
      [] e.event = "PartEnd" ->
            /\ PartEnd /\ starved = e.starved
            /\ (sp' = "setup") => partSize' = e.part
      [] e.event = "SearchHandler" -> SearchHandler
      [] e.event = "SearchExit" ->
            /\ SearchExit /\ parentStatus' = e.status
      [] OTHER -> FALSE

\* cc finishing is not seen: the parent learns it at a load.  Only just
\* before an event that loads.
SilentPart ==
    /\ CcFinish
    /\ \E t \in ViablePIDs :
         /\ Ev(t).event \in {"SearchSetup", "ReExpand"}
         /\ Ev(t).jitLoads > jitLoads

-----------------------------------------------------------------------------
\* ---- dist ---------------------------------------------------------------
\* A poll reads the frames that have arrived, a prefix of each connection's
\* (DistPollUpTo); it names the slots whose HELLO or READY it handled
\* (dist_handle), which orders it with the writes it read.
PollHandled(t, n) ==
    {i \in DSlots : sfd[i] # 0 /\ \E x \in 1..n[i] : w2c[sfd[i]][x].t = t}
PollRange(i) ==
    IF sfd[i] = 0 THEN {0}
    ELSE 0..Len(w2c[sfd[i]]) \cup (IF wst[sfd[i]] = "gone" THEN {-1} ELSE {})
Prefixes == {n \in [DSlots -> -1..Max({Len(w2c[j]) : j \in DWorkers})] :
                \A i \in DSlots : n[i] \in PollRange(i)}

MatchDist(e) ==
    LET j == ProcOf(e) IN
    CASE e.event = "DistWaitDone" -> DistWaitDone
      [] e.event = "DistLevel" ->
            /\ DistLevel /\ lv = e.lv /\ dser' = e.ser
      [] e.event = "DistLoop" ->
            /\ DistLoop
            /\ {<<b, bpeer'[b]>> : b \in {x \in 1..DMaxNB : bpeer'[x] > 0 /\ bpeer[x] # bpeer'[x]}} = ToSet(e.sent)
            /\ dph' = e.next
      [] e.event = "DistPoll" ->
            /\ \E n \in Prefixes, m \in 0..NJ :
                 /\ DistPollUpTo(n, m)
                 /\ PollHandled("HELLO", n) = ToSet(e.hello)
                 /\ PollHandled("READY", n) = ToSet(e.ready)
            /\ {<<i, sfd'[i]>> : i \in {x \in DSlots : sfd'[x] # 0 /\ sfd[x] # sfd'[x]}} = ToSet(e.accepted)
            /\ {i \in DSlots : sfd[i] # 0 /\ sfd'[i] = 0} = ToSet(e.dropped)
            /\ {b \in 1..DMaxNB : bpeer[b] > 0 /\ bpeer'[b] = -2} = ToSet(e.kept)
      [] e.event = "DistMerge" ->
            /\ DistMerge /\ cb = e.b /\ lv = e.lv /\ (bpeer[cb] = -1) = e.self
            /\ Len(dsearch'.acc) = e.nstates
      [] e.event = "DistCheckpoint" -> DistCheckpoint
      [] e.event = "DistNoCheckpoint" -> DistNoCheckpoint
      [] e.event = "DistKill" -> DistKill
      [] e.event = "DistRecover" ->
            /\ DistRecover /\ lv' = e.lv /\ cb' = e.b
      [] e.event = "JoinConnect" -> JoinConnect(j)
      [] e.event = "WorkerGetSpec" -> WorkerGetSpec(j)
      [] e.event = "WorkerReady" -> WorkerReady(j)
      [] e.event = "WorkerServe" ->
            /\ WorkerServeU(j, ToSet(e.unclean))
            /\ Head(c2w[j]).ser = e.ser /\ Head(c2w[j]).b = e.b
      [] e.event = "WorkerSilent" -> WorkerSilent(j)
      [] e.event = "WorkerLeave" -> WorkerLeave(j)
      [] OTHER -> FALSE

-----------------------------------------------------------------------------
\* ---- run ----------------------------------------------------------------
MatchRun(e) ==
    CASE e.event = "RunInitStates" ->
            /\ RunInitStates
            /\ \A s \in 1..RInit : rhalf'[s] = e.halves[s]
      [] e.event = "RunLevel" ->
            /\ RunLevel /\ rpc' = e.next
      [] e.event = "RunParallel" ->
            \* the states given back are those whose successors went to the
            \* search's half; the workers' half in the order it settled
            /\ LET kids == {e.first + s - 1 : s \in DOMAIN e.halves}
                   gb == {t \in rnext..(e.next - 1) :
                            \E s \in DOMAIN e.halves : RPar(e.first + s - 1) = t /\ e.halves[s] = "lo"}
               IN RunParallelWith(gb, [t \in {x \in kids : e.halves[x - e.first + 1] = "hi"} |->
                                         e.ranks[t - e.first + 1]])
            /\ rnext' = e.next
            /\ \A s \in DOMAIN e.halves : rhalf'[e.first + s - 1] = e.halves[s]
      [] e.event = "RunExpandOne" ->
            /\ RunExpandOne /\ rnext = e.s /\ rpc' = e.next
      [] e.event = "RunLevelEnd" ->
            /\ RunLevelEnd /\ rnext = e.next /\ rgoneStates' = e.goneStates
            /\ rzero' = ToSet(e.zero)
      [] e.event = "RunCkptSkip" -> RunCkptSkip
      [] e.event = "RunCkptOpen" -> RunCkptOpen
      [] e.event = "RunCkptWritten" -> RunCkptWritten
      [] e.event = "RunCkptRename" ->
            /\ RunCkptRename /\ rdisk'.next = e.next /\ rdisk'.n = e.n
      [] e.event = "RunCkptFail" -> RunCkptFail
      [] e.event = "RunErrorEnd" -> RunErrorEnd
      [] e.event = "RunKill" -> RunKill
      [] e.event = "RunRecover" ->
            /\ RunRecover /\ rnw' = e.nw /\ rmeta' = e.metadir
            /\ rnext' = e.next /\ rn' = e.n
      [] OTHER -> FALSE

\* The periodic let_go's zeroed states, where the event carries them.
RunZeroCheck(e) == "zero" \in DOMAIN e => rzero' = ToSet(e.zero)

-----------------------------------------------------------------------------
MatchEvent(t) ==
    LET e == Ev(t) IN
    CASE TFocus = "part" -> MatchPart(e)
      [] TFocus = "dist" -> MatchDist(e)
      [] TFocus = "run"  -> MatchRun(e) /\ RunZeroCheck(e)

TraceInit == Init /\ tpc = [t \in Tids |-> 1]

TraceNext ==
    \/ /\ ThreadsWithEvents # {}
       /\ \E t \in ViablePIDs :
            /\ MatchEvent(t)
            /\ tpc' = [tpc EXCEPT ![t] = @ + 1]
    \/ /\ ThreadsWithEvents # {}
       /\ TFocus = "part"
       /\ SilentPart
       /\ UNCHANGED <<distVars, runVars, tpc>>
    \/ /\ ThreadsWithEvents = {}
       /\ UNCHANGED <<vars, tpc>>

\* The base actions of one focus leave the others' variables alone.
TraceStep ==
    /\ TraceNext
    /\ (TFocus = "part" /\ ThreadsWithEvents # {}) => UNCHANGED <<distVars, runVars>>
    /\ (TFocus = "dist" /\ ThreadsWithEvents # {}) => UNCHANGED <<partVars, runVars>>
    /\ (TFocus = "run"  /\ ThreadsWithEvents # {}) => UNCHANGED <<partVars, distVars>>

TraceSpec == TraceInit /\ [][TraceStep]_<<vars, tpc>> /\ WF_<<vars, tpc>>(TraceStep)

\* Every event of every process is matched.
TraceMatched == <>(ThreadsWithEvents = {})

\* Invariants a real run must keep (no fault-only ones).
TraceInv ==
    /\ TypeOK
    /\ OneClaim /\ EarliestOwner /\ LocStableAtMerge /\ FpSetExact
    /\ MergedOnce /\ AcceptOnlyAssigned /\ KnownSubsetSeen
    /\ CompleteOrUnused
=============================================================================
