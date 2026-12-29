------------------------------- MODULE Trace -------------------------------
(*
 * Trace validation of base.tla against NDJSON traces of the instrumented
 * manyan binary (see instrumentation-spec.md).
 *
 * One global total order: every instrumented process (the search, forked
 * workers, -join workers, tlasm) takes `seq` from one atomic counter in shared
 * memory (a file-backed counter for -join / tlasm processes) immediately before
 * or after the traced step and appends one line to its own trace file; the
 * harness merges the files by seq.  So the Category A single-cursor pattern
 * applies; no timebox is needed.
 *
 * The abstract graph (St, Init0, Succ, Owner, Unclean, Violating) is read from
 * ../traces/graph.json, written by the harness from the model under test
 * (state names are the hex of the 64-bit fingerprint).
 *)
EXTENDS base, Json, IOUtils, Sequences, Integers, FiniteSets, TLC

JsonFile ==
    IF "JSON" \in DOMAIN IOEnv THEN IOEnv.JSON
    ELSE "../traces/trace.ndjson"
GraphFile ==
    IF "GRAPH" \in DOMAIN IOEnv THEN IOEnv.GRAPH
    ELSE "../traces/graph.json"

TraceLog == TLCEval(
    LET all == ndJsonDeserialize(JsonFile)
    IN SelectSeq(all, LAMBDA x : /\ "tag" \in DOMAIN x /\ x.tag = "trace" /\ "event" \in DOMAIN x))
ASSUME Len(TraceLog) > 0

TraceGraph == TLCEval(JsonDeserialize(GraphFile))
ToSet(seq) == {seq[i] : i \in 1..Len(seq)}
TraceSt == DOMAIN TraceGraph.states
TraceInit0 == ToSet(TraceGraph.init)
TraceSucc == [s \in TraceSt |-> ToSet(TraceGraph.states[s].succ)]
TraceOwner == [s \in TraceSt |-> TraceGraph.states[s].owner]
TraceUnclean == {s \in TraceSt : TraceGraph.states[s].unclean}
TraceViolating == {s \in TraceSt : TraceGraph.states[s].violating}


\* ---------------------------------------------------------------------------
\* tlasm universe of the run under test (../traces/tlasm.json, written by the harness)
\* ---------------------------------------------------------------------------
TlFile == IF "TLASM" \in DOMAIN IOEnv THEN IOEnv.TLASM ELSE "../traces/tlasm.json"
TraceTl0 == TLCEval(JsonDeserialize(TlFile))
TraceDeps == ToSet(TraceTl0.deps)
TraceNameSeq == TraceTl0.names
TraceFilesOf == [d \in TraceDeps |-> ToSet(TraceTl0.files[d])]
TraceFileDep == [n \in ToSet(TraceTl0.names) |-> TraceTl0.dep[n]]
TraceHasAttr == [d \in TraceDeps |-> TraceTl0.has_attr[d]]
TraceExportIgnored == [d \in TraceDeps |-> ToSet(TraceTl0.export_ignored[d])]
TraceFold == [n \in ToSet(TraceTl0.names) |-> n]
TraceIsTla == [n \in ToSet(TraceTl0.names) |-> TraceTl0.is_tla[n]]
TraceTask == [p \in {1, 2} |-> [kind |-> TraceTl0.tasks[p].kind, dep |-> TraceTl0.tasks[p].dep]]

VARIABLE l      \* position in TraceLog (1-based)
VARIABLE sil    \* silent steps taken since the last event (bounded: no unobserved cycle)
traceVars == <<l, sil>>
MaxSilent == 4
logline == TraceLog[l]
ev == logline.event
Ev(n) == ev.name = n
Pid == ev.pid          \* partition k, worker id, tlasm process, or 0
Arg == ev.arg          \* a state (fingerprint name) or a peer id
St1(f) == ev.state[f]  \* a captured field of the post-state snapshot

\* ---------------------------------------------------------------------------
\* Post-state validation: every field the instrumentation captures (see
\* instrumentation-spec.md section 1) is compared with the primed spec state.
\* ---------------------------------------------------------------------------
CoordPost ==
    /\ cStatus' = St1("status") /\ cLevel' = St1("level") /\ cTotal' = St1("total")
    /\ cGen' = St1("generated") /\ cNew' = St1("new") /\ cPc' = St1("pc")
HeldP(k) == Cardinality({s \in St : wPar'[k][s] # NoSt})
WorkerPost(k) ==
    /\ HeldP(k) = St1("held") /\ Cardinality(wNow'[k]) = St1("now")
    /\ Cardinality(wNext'[k]) = St1("next") /\ Cardinality(wDone'[k]) = St1("done")
    /\ wPc'[k] = St1("pc") /\ wProc'[k] = St1("proc")
FpPost ==
    /\ Len(fpOrder') = St1("nstates") /\ fpExp' = St1("expanded") /\ fpGen' = St1("generated")
    /\ fpStatus' = St1("status") /\ fpPc' = St1("pc") /\ fpSeen' = St1("seen")
    /\ (IF ckpt' = NoCkpt THEN -1 ELSE Len(ckpt'.order)) = St1("ckpt_nstates")
WkPost ==
    /\ cl'.st = St1("claim") /\ str' = St1("str") /\ wStatus' = St1("status")
    /\ alive'[Pid] = St1("alive") /\ pc'[Pid] = St1("pc")
    /\ nextB' = St1("next") /\ cancelState' = St1("cancel_state") /\ limitHit' = St1("limit_hit")
TlPost ==
    /\ tlM' = ToSet(St1("manifest")) /\ (IF tlL' = NoLock THEN {} ELSE tlL'.files) = ToSet(St1("lock"))
    /\ {tlD'[k].spell : k \in DOMAIN tlD'} = ToSet(St1("dir"))
    /\ tlStat'[Pid] = St1("status") /\ tlPc'[Pid] = St1("pc")

\* ---------------------------------------------------------------------------
\* Wrappers: match the event, call the base action (never bypassed), validate,
\* advance the cursor.  `OnlyPt` etc. say which subsystem's variables move.
\* ---------------------------------------------------------------------------
OnlyPt(A) == A /\ UNCHANGED <<fpVars, wkVars, mwVars, tlVars>>
OnlyFp(A) == A /\ UNCHANGED <<ptVars, wkVars, mwVars, tlVars>>
OnlyWk(A) == A /\ UNCHANGED <<ptVars, fpVars, mwVars, tlVars>>
OnlyTl(A) == A /\ UNCHANGED <<ptVars, fpVars, wkVars, mwVars>>

TracePart ==
    \/ Ev("CoordHandshake")     /\ OnlyPt(CoordHandshake)      /\ CoordPost
    \/ Ev("CoordRouteInitial")  /\ OnlyPt(CoordRouteInitial)   /\ CoordPost
    \/ Ev("CoordCloseSend")     /\ OnlyPt(CoordCloseSend)      /\ CoordPost
    \/ Ev("CoordRecvCount")     /\ OnlyPt(CoordRecvCount(Pid)) /\ CoordPost
    \/ Ev("CoordCloseDone")     /\ OnlyPt(CoordCloseDone)      /\ CoordPost
    \/ Ev("CoordSendNext")      /\ OnlyPt(CoordSendNext(Pid))  /\ CoordPost
    \/ Ev("CoordRecvOut")       /\ OnlyPt(CoordRecvOut(Pid))   /\ CoordPost
    \/ Ev("CoordLevelEnd")      /\ OnlyPt(CoordLevelEnd)       /\ CoordPost
    \/ Ev("CoordBehavior")      /\ OnlyPt(CoordBehavior)       /\ CoordPost
    \/ Ev("CoordEnd")           /\ OnlyPt(CoordEnd)            /\ CoordPost
    \/ Ev("CoordExit")          /\ OnlyPt(CoordExit)           /\ CoordPost
    \/ Ev("CoordDropDead")      /\ OnlyPt(CoordDropDead(Pid))  /\ CoordPost
    \/ Ev("CoordDropStalled")   /\ OnlyPt(CoordDropStalled(Pid)) /\ CoordPost
    \/ Ev("CoordLimit")         /\ OnlyPt(CoordLimit)          /\ CoordPost
    \/ Ev("CoordDropLateHello") /\ OnlyPt(CoordDropLateHello)  /\ CoordPost
    \/ Ev("WorkerRecvNext")     /\ OnlyPt(WorkerRecvNext(Pid))   /\ WorkerPost(Pid)
    \/ Ev("WorkerTakeAdd")      /\ OnlyPt(WorkerTakeAdd(Pid))    /\ WorkerPost(Pid)
    \/ Ev("PartExpand")         /\ OnlyPt(PartExpand(Pid, Arg))  /\ WorkerPost(Pid)
    \/ Ev("LinkAddsFlush")      /\ OnlyPt(LinkAddsFlush(Pid, Arg)) /\ WorkerPost(Pid)
    \/ Ev("WorkerSendOut")      /\ OnlyPt(WorkerSendOut(Pid))    /\ WorkerPost(Pid)
    \/ Ev("WorkerRecvLink")     /\ OnlyPt(WorkerRecvLink(Pid, Arg)) /\ WorkerPost(Pid)
    \/ Ev("WorkerRecvClose")    /\ OnlyPt(WorkerRecvClose(Pid))  /\ WorkerPost(Pid)
    \/ Ev("LinkCloseSendMark")  /\ OnlyPt(LinkCloseSendMark(Pid, Arg)) /\ WorkerPost(Pid)
    \/ Ev("LinkCloseEnterWait") /\ OnlyPt(LinkCloseEnterWait(Pid)) /\ WorkerPost(Pid)
    \/ Ev("LinkCloseWaitDone")  /\ OnlyPt(LinkCloseWaitDone(Pid)) /\ WorkerPost(Pid)
    \/ Ev("LinkCloseLostRead")  /\ OnlyPt(LinkCloseLostRead(Pid)) /\ WorkerPost(Pid)
    \/ Ev("LinkCloseLostStop")  /\ OnlyPt(LinkCloseLostStop(Pid)) /\ WorkerPost(Pid)
    \/ Ev("WorkerPartTurn")     /\ OnlyPt(WorkerPartTurn(Pid))   /\ WorkerPost(Pid)
    \/ Ev("WorkerRecvEnd")      /\ OnlyPt(WorkerRecvEnd(Pid))    /\ WorkerPost(Pid)
    \/ Ev("WorkerCoordinatorGone") /\ OnlyPt(WorkerCoordinatorGone(Pid)) /\ WorkerPost(Pid)
    \/ Ev("WorkerStall")        /\ OnlyPt(WorkerStall(Pid))      /\ WorkerPost(Pid)
    \/ Ev("WorkerCrash")        /\ OnlyPt(WorkerCrash(Pid))      /\ WorkerPost(Pid)

TraceFp ==
    \/ Ev("InitInsert")      /\ OnlyFp(InitInsert(Arg))   /\ FpPost
    \/ Ev("InitDone")        /\ OnlyFp(InitDone)          /\ FpPost
    \/ Ev("ExpandBegin")     /\ OnlyFp(ExpandBegin)       /\ FpPost
    \/ Ev("ExpandSucc")      /\ OnlyFp(ExpandSucc(Arg))   /\ FpPost
    \/ Ev("ExpandEnd")       /\ OnlyFp(ExpandEnd)         /\ FpPost
    \/ Ev("NoDuePoint")      /\ OnlyFp(NoDuePoint)        /\ FpPost
    \/ Ev("CheckpointDue")   /\ OnlyFp(CheckpointDue)     /\ FpPost
    \/ Ev("CkptWriteTmp")    /\ OnlyFp(CkptWriteTmp)      /\ FpPost
    \/ Ev("CkptRename")      /\ OnlyFp(CkptRename)        /\ FpPost
    \/ Ev("CkptWriteFails")  /\ OnlyFp(CkptWriteFails)    /\ FpPost
    \/ Ev("FinishOk")        /\ OnlyFp(FinishOk)          /\ FpPost
    \/ Ev("StartRecover")    /\ OnlyFp(StartRecover)      /\ FpPost
    \/ Ev("RecoverInsert")   /\ OnlyFp(RecoverInsert)     /\ FpPost
    \/ Ev("RecoverRestore")  /\ OnlyFp(RecoverRestore)    /\ FpPost
    \/ Ev("FpCrash")         /\ OnlyFp(FpCrash)           /\ FpPost

TraceWk ==
    \/ Ev("CheckStart")      /\ OnlyWk(CheckStart)        /\ WkPost
    \/ Ev("ResetCheck")      /\ OnlyWk(ResetCheck)        /\ WkPost
    \/ Ev("CheckEnd")        /\ OnlyWk(CheckEnd)          /\ WkPost
    \/ Ev("SStart")          /\ OnlyWk(SStart)            /\ WkPost
    \/ Ev("SGo")             /\ OnlyWk(SGo(Arg))          /\ WkPost
    \/ Ev("SRunOwn")         /\ OnlyWk(SRunOwn)           /\ WkPost
    \/ Ev("SMergeWait")      /\ OnlyWk(SMergeWait)        /\ WkPost
    \/ Ev("SMergeable")      /\ OnlyWk(SMergeable)        /\ WkPost
    \/ Ev("SClosePollReady") /\ OnlyWk(SClosePollReady)   /\ WkPost
    \/ Ev("SClosePollEINTR") /\ OnlyWk(SClosePollEINTR)   /\ WkPost
    \/ Ev("SCloseRead")      /\ OnlyWk(SCloseRead)        /\ WkPost
    \/ Ev("SStopWorkers")    /\ OnlyWk(SStopWorkers)      /\ WkPost
    \/ Ev("SReportInLevel")  /\ OnlyWk(SReportInLevel)    /\ WkPost
    \/ Ev("InternCas")       /\ OnlyWk(InternCas(Pid))    /\ WkPost
    \/ Ev("InternStore")     /\ OnlyWk(InternStore(Pid))  /\ WkPost
    \/ Ev("InternWaitStep")  /\ OnlyWk(InternWaitStep(Pid)) /\ WkPost
    \/ Ev("ClaimCas")        /\ OnlyWk(ClaimCas(Pid))     /\ WkPost
    \/ Ev("SettleCas")       /\ OnlyWk(SettleCas(Pid))    /\ WkPost
    \/ Ev("SettleStore")     /\ OnlyWk(SettleStore(Pid))  /\ WkPost
    \/ Ev("OwnStep")         /\ OnlyWk(OwnStep(Pid))      /\ WkPost
    \/ Ev("BatchDone")       /\ OnlyWk(BatchDone(Pid))    /\ WkPost
    \/ Ev("WReadGo")         /\ OnlyWk(WReadGo(Pid))      /\ WkPost
    \/ Ev("WTake")           /\ OnlyWk(WTake(Pid))        /\ WkPost
    \/ Ev("WSendX")          /\ OnlyWk(WSendX(Pid))       /\ WkPost
    \/ Ev("WDie")            /\ OnlyWk(WDie(Pid))         /\ WkPost
    \/ Ev("ClaimSkip")      /\ OnlyWk(ClaimSkip(Pid))   /\ WkPost
    \/ Ev("SDie")            /\ OnlyWk(SDie)              /\ WkPost
    \/ Ev("SLimitPoll")     /\ OnlyWk(SLimitPoll)       /\ WkPost
    \/ Ev("CancelCas")       /\ OnlyWk(CancelCas)         /\ WkPost
    \/ Ev("CancelStore")     /\ OnlyWk(CancelStore)       /\ WkPost
    \/ Ev("SignalCancelHandler") /\ OnlyWk(SignalCancelHandler) /\ WkPost
    \/ Ev("PausePollEINTR")  /\ OnlyWk(PausePollEINTR)    /\ WkPost
    \/ Ev("PauseRead")       /\ OnlyWk(PauseRead)         /\ WkPost
    \/ Ev("SMergeYield")     /\ OnlyWk(SMergeYield)      /\ WkPost
    \/ Ev("SMergeableYield") /\ OnlyWk(SMergeableYield)  /\ WkPost
    \/ Ev("SClosePollTimeout") /\ OnlyWk(SClosePollTimeout) /\ WkPost
    \/ Ev("PauseEnter")      /\ OnlyWk(PauseEnter)       /\ WkPost
    \/ Ev("PausePollReady")  /\ OnlyWk(PausePollReady)   /\ WkPost
    \/ Ev("PausePollTimeout") /\ OnlyWk(PausePollTimeout) /\ WkPost
    \/ Ev("SStartAfterPause") /\ OnlyWk(SStartAfterPause) /\ WkPost
    \/ Ev("LimitSample")     /\ OnlyWk(LimitSample)      /\ WkPost
    \/ Ev("SWorkersAlive")   /\ OnlyWk(SWorkersAlive(Arg, Arg)) /\ Pid = S /\ WkPost
    \/ Ev("WWorkersAlive")   /\ OnlyWk(WWorkersAlive(Pid, Arg)) /\ WkPost

TraceTl ==
    \/ Ev("TlRead")           /\ OnlyTl(TlRead(Pid))           /\ TlPost
    \/ Ev("TlEdit")           /\ OnlyTl(TlEdit(Pid))           /\ TlPost
    \/ Ev("TlResolve")        /\ OnlyTl(TlResolve(Pid))        /\ TlPost
    \/ Ev("TlStage")          /\ OnlyTl(TlStage(Pid))          /\ TlPost
    \/ Ev("TlRename")         /\ OnlyTl(TlRename(Pid))         /\ TlPost
    \/ Ev("TlRemove")         /\ OnlyTl(TlRemove(Pid))         /\ TlPost
    \/ Ev("TlLockTmp")        /\ OnlyTl(TlLockTmp(Pid))        /\ TlPost
    \/ Ev("TlLockRename")     /\ OnlyTl(TlLockRename(Pid))     /\ TlPost
    \/ Ev("TlManifestTmp")    /\ OnlyTl(TlManifestTmp(Pid))    /\ TlPost
    \/ Ev("TlManifestRename") /\ OnlyTl(TlManifestRename(Pid)) /\ TlPost
    \/ Ev("TlCrash")          /\ OnlyTl(TlCrash(Pid))          /\ TlPost

\* ---------------------------------------------------------------------------
\* Silent actions (tightly constrained): the EOF on a link is read by link_poll
\* without an event of its own; it is allowed only when the next event is one that
\* needs that link to be dead.
\* ---------------------------------------------------------------------------
SilentLinkDead ==
    /\ \E k \in Parts, j \in Parts :
           /\ ev.pid = k
           /\ ev.name \in {"LinkCloseLostRead", "LinkCloseLostStop", "WorkerPartTurn", "LinkCloseWaitDone"}
           /\ OnlyPt(LinkNoticeDead(k, j))

\* The environment's steps leave no event of their own: a signal that lands on a blocked call,
\* the clock running out, the user's Enter.  Each fires only before the event that needs it
\* (so no silent step ends in a dead branch), at most MaxSilent between two events.
SilentWk ==
    \/ /\ ev.name \in {"SClosePollEINTR", "PausePollEINTR", "PauseRead"}
       /\ ~eintr[Pid] /\ OnlyWk(SignalPlain(Pid))
    \/ /\ Ev("SCloseRead") /\ St1("pc") = "gone" /\ ~eintr[Pid]
       /\ OnlyWk(SignalPlain(Pid))
    \/ /\ Ev("LimitSample")
       /\ OnlyWk(TimeElapses)
    \/ /\ ev.name \in {"PausePollReady", "PauseRead"}
       /\ OnlyWk(StdinEnter)

TraceNext ==
    \/ /\ l <= Len(TraceLog)
       /\ (TracePart \/ TraceFp \/ TraceWk \/ TraceTl)
       /\ l' = l + 1 /\ sil' = 0
    \/ /\ l <= Len(TraceLog) /\ sil < MaxSilent
       /\ (SilentLinkDead \/ SilentWk)
       /\ UNCHANGED l /\ sil' = sil + 1
    \/ /\ l > Len(TraceLog) /\ UNCHANGED <<vars, l, sil>>

TraceInit == Init /\ l = 1 /\ sil = 0

TraceSpec == TraceInit /\ [][TraceNext]_<<vars, l, sil>> /\ WF_<<vars, l, sil>>(TraceNext)

\* the whole trace was consumed
TraceMatched == <>(l > Len(TraceLog))

\* only safety invariants that every real execution satisfies (no fault-injection invariants)
TraceSafe == PtTypeOK /\ PartitionOwnership /\ FpTypeOK /\ CheckpointAtomic /\ WkTypeOK /\ ClaimOwnership
=============================================================================
