------------------------------- MODULE Trace -------------------------------
(***************************************************************************)
(* Trace validation of base.tla.  An instrumented Manyan writes one NDJSON *)
(* line per step of the protocols of base.tla (see instrumentation-spec.md)*)
(*                                                                         *)
(*   {"tag": "trace", "event": {"name": "...", ...args..., "state": {...}}} *)
(*                                                                         *)
(* A wrapper matches the event of the line, calls the base action, checks  *)
(* the post-state the harness captured, and moves the cursor `l`.  The five *)
(* components share no variable; a trace is of one component, the others   *)
(* stay at their initial state.  Silent actions: none are needed, every     *)
(* step of base.tla is an event, so a step the harness cannot see is a      *)
(* step the harness has to add.                                             *)
(***************************************************************************)
EXTENDS base, Json, IOUtils, Sequences, TLC

(*************************** trace loading *********************************)
JsonFile ==
    IF "JSON" \in DOMAIN IOEnv THEN IOEnv.JSON
    ELSE "../traces/trace.ndjson"

TraceLog == TLCEval(
    LET all == ndJsonDeserialize(JsonFile)
    IN SelectSeq(all, LAMBDA x :
        /\ "tag" \in DOMAIN x
        /\ x.tag = "trace"
        /\ "event" \in DOMAIN x))

ASSUME Len(TraceLog) > 0

\* The first line of the file is the harness's model: {"tag": "config", ...}.
TraceCfg == TLCEval(
    LET all == ndJsonDeserialize(JsonFile)
    IN all[CHOOSE i \in 1..Len(all) : "tag" \in DOMAIN all[i] /\ all[i].tag = "config"])

\* The constants of base.tla that the harness's model fixes.
TraceNewPer == [k \in 0..(NLevels - 1) |-> TraceCfg.new_per[k + 1]]
TraceGenPer == [k \in 0..(NLevels - 1) |-> TraceCfg.gen_per[k + 1]]
TraceVictims == {TraceCfg.victims[i] : i \in 1..Len(TraceCfg.victims)}
TraceTlWant == [p \in Procs |-> TraceCfg.tl_want[p]]
TraceBkWant == [p \in Procs |-> TraceCfg.bk_want[p]]

VARIABLE l         \* the position in TraceLog, 1-indexed
traceVars == <<l>>

logline == TraceLog[l]
ev == logline.event
st == ev.state

IsEvent(name) == l <= Len(TraceLog) /\ ev.name = name

ToSet(seq) == {seq[i] : i \in 1..Len(seq)}

(************************** post-state checks ******************************)
\* Each component's variables, as the harness captures them.  A field the
\* harness captures is a field checked here; the model-only variables are
\* listed in instrumentation-spec.md.

JoinPost ==
    /\ jpc' = st.jpc
    /\ jidx' = st.jidx
    /\ jok' = st.jok
    /\ jover' = st.jover
    /\ jcur' = st.jcur
    /\ jnames' = st.jnames
    /\ jfs' = ToSet(st.jfs)
    /\ jouter' = ToSet(st.jouter)
    /\ jtouched' = ToSet(st.touched)

ViewPost ==
    /\ vph' = st.vph
    /\ (st.vph = "decided" => vres'.code = st.code /\ vres'.real = st.real)

ChunkOf(f) == IF f = NoDisk THEN -1 ELSE f.n
SumsOf(f) == IF f = NoDisk THEN FALSE ELSE f.sums
BadOf(f) == IF f = NoDisk THEN FALSE ELSE f.bad

CkptPost ==
    /\ ckpc' = st.ckpc
    /\ ck'.nst = st.nst
    /\ ck'.exp = st.exp
    /\ ck'.gen = st.gen
    /\ ck'.gr.n = st.growth_n
    /\ ck'.gr.d = st.growth_d
    /\ ChunkOf(dtmp') = st.tmp_chunks          \* -1: there is no checkpoint.tmp
    /\ SumsOf(dtmp') = st.tmp_sums
    /\ ChunkOf(dfile') = st.file_chunks        \* -1: there is no checkpoint
    /\ SumsOf(dfile') = st.file_sums
    /\ BadOf(dfile') = st.file_bad

FileState(n) == IF tfs'[FinalPath(n)] = 0 THEN "absent" ELSE tino'[tfs'[FinalPath(n)]]
TmpFiles == {n \in {"M", "L", "J"} : \E q \in Procs : tfs'[TmpPath(n, q)] /= 0}

TlasmPost(p) ==
    /\ tip'[p] = st.ip
    /\ tst'[p] = st.status
    /\ tdied'[p] = st.died
    /\ FileState("M") = st.M
    /\ FileState("Old") = st.Old
    /\ FileState("L") = st.L
    /\ FileState("J") = st.J
    /\ TmpFiles = ToSet(st.tmps)

BkPost(p) ==
    /\ bkst'[p] = st.status
    /\ bktries'[p] = st.tries
    /\ IF st.installed
       THEN /\ bkd' /= NoInstall
            /\ bkd'.gen = st.gen
            /\ bkd'.ents = ToSet(st.entries)
       ELSE bkd' = NoInstall

(**************************** action wrappers ******************************)
Advance == l' = l + 1

TJoinRecvSpec ==
    /\ IsEvent("JoinRecvSpec")
    /\ JoinRecvSpecFrame(ev.frame)              \* the file list the coordinator sent
    /\ JoinPost
    /\ Advance

TJoinWriteName ==
    /\ IsEvent("JoinWriteName")
    /\ JoinWriteName(ev.write_ok)
    /\ JoinPost
    /\ Advance

TJoinLoadDone ==
    /\ IsEvent("JoinLoadDone")
    /\ JoinLoadDone
    /\ JoinPost
    /\ Advance

TJoinCleanupRemove ==
    /\ IsEvent("JoinCleanupRemove")
    /\ JoinCleanupRemove
    /\ JoinPost
    /\ Advance

TJoinCleanupDone ==
    /\ IsEvent("JoinCleanupDone")
    /\ JoinCleanupDone
    /\ JoinPost
    /\ Advance

\* The instance of the state graph the harness dumps at live_setup.
TraceInstance ==
    LET n == Len(ev.view)
        S == 0..(n - 1)
    IN [S |-> S,
        E |-> {<<ev.edges[i][1], ev.edges[i][2]>> : i \in 1..Len(ev.edges)},
        L |-> [s \in S |-> ToSet(ev.labels[s + 1])],
        V |-> [s \in S |-> ev.view[s + 1]],
        I |-> ToSet(ev.init),
        F |-> ev.fair,
        phi |-> Forms[ev.formula],
        rep |-> [v \in 0..1 |-> 0]]

TViewPick ==
    /\ IsEvent("ViewPick")
    /\ \E rep \in [0..1 -> 0..(Len(ev.view) - 1)] :
          ViewPickInst([TraceInstance EXCEPT !.rep = rep])
    /\ ViewPost
    /\ Advance

TViewDecide ==
    /\ IsEvent("ViewDecide")
    /\ ViewDecide
    /\ ViewPost
    /\ Advance

TCkBoundary == IsEvent("CkBoundary") /\ CkBoundary /\ CkptPost /\ Advance
TCkSeqExpand == IsEvent("CkSeqExpand") /\ CkSeqExpand /\ CkptPost /\ Advance
TCkSeqDue == IsEvent("CkSeqDue") /\ CkSeqDue /\ CkptPost /\ Advance
TCkLevelEnd == IsEvent("CkLevelEnd") /\ CkLevelEnd /\ CkptPost /\ Advance
TCkPartBegin == IsEvent("CkPartBegin") /\ CkPartBegin /\ CkptPost /\ pt'.end = ev.end /\ pt'.n = ev.claims /\ Advance
TCkWorkerExpand ==
    /\ IsEvent("CkWorkerExpand")
    /\ CkWorkerExpand(ev.state_index)
    /\ pt'.st[ev.state_index] = ev.outcome         \* "claimed" or "given"
    /\ CkptPost
    /\ Advance
TCkPartMerge == IsEvent("CkPartMerge") /\ CkPartMerge /\ CkptPost /\ Advance
TCkGivenExpand == IsEvent("CkGivenExpand") /\ CkGivenExpand(ev.state_index) /\ CkptPost /\ Advance
TCkPartEnd == IsEvent("CkPartEnd") /\ CkPartEnd /\ CkptPost /\ pt'.halved = ev.halved /\ Advance
TCkLevelEndParts == IsEvent("CkLevelEndParts") /\ CkLevelEndParts /\ CkptPost /\ Advance
TCkLevelEndCheckpoint == IsEvent("CkLevelEndCheckpoint") /\ CkLevelEndCheckpoint /\ CkptPost /\ Advance
TCkCpOpen == IsEvent("CkCpOpen") /\ CkCpOpen /\ CkptPost /\ Advance
TCkCpWriteBody == IsEvent("CkCpWriteBody") /\ CkCpWriteBody /\ CkptPost /\ Advance
TCkCpWriteSums == IsEvent("CkCpWriteSums") /\ CkCpWriteSums /\ CkptPost /\ Advance
TCkCpClose == IsEvent("CkCpClose") /\ CkCpClose /\ CkptPost /\ Advance
TCkCpRename == IsEvent("CkCpRename") /\ CkCpRename /\ CkptPost /\ Advance
TCkCpWriteFails == IsEvent("CkCpWriteFails") /\ CkCpWriteFails /\ CkptPost /\ Advance
TCkCrash == IsEvent("CkCrash") /\ CkCrash /\ CkptPost /\ Advance
TCkRecover == IsEvent("CkRecover") /\ CkRecover /\ CkptPost /\ Advance

TTlRead == IsEvent("TlRead") /\ TlRead(ev.proc) /\ TlasmPost(ev.proc) /\ Advance
TTlOpen == IsEvent("TlOpen") /\ TlOpen(ev.proc) /\ TlasmPost(ev.proc) /\ Advance
TTlWrite == IsEvent("TlWrite") /\ TlWrite(ev.proc) /\ TlasmPost(ev.proc) /\ Advance
TTlStageFails == IsEvent("TlStageFails") /\ TlStageFails(ev.proc) /\ TlasmPost(ev.proc) /\ Advance
TTlRename == IsEvent("TlRename") /\ TlRename(ev.proc) /\ TlasmPost(ev.proc) /\ Advance
TTlRemove == IsEvent("TlRemove") /\ TlRemove(ev.proc) /\ TlasmPost(ev.proc) /\ Advance
TTlCrash == IsEvent("TlCrash") /\ TlCrash(ev.proc) /\ TlasmPost(ev.proc) /\ Advance

TBkTest == IsEvent("BkTest") /\ BkTest(ev.proc) /\ BkPost(ev.proc) /\ Advance
TBkReturn == IsEvent("BkReturn") /\ BkReturn(ev.proc) /\ BkPost(ev.proc) /\ Advance
TBkPrepare == IsEvent("BkPrepare") /\ BkPrepare(ev.proc) /\ BkPost(ev.proc) /\ Advance
TBkRename == IsEvent("BkRename") /\ BkRename(ev.proc) /\ BkPost(ev.proc) /\ Advance
TBkRmEntry == IsEvent("BkRmEntry") /\ BkRmEntry(ev.proc) /\ BkPost(ev.proc) /\ Advance
TBkRmDir == IsEvent("BkRmDir") /\ BkRmDir(ev.proc) /\ BkPost(ev.proc) /\ Advance
TBkSignal == IsEvent("BkSignal") /\ BkSignal(ev.proc) /\ BkPost(ev.proc) /\ Advance

(************************ init, next, specification ************************)
TraceInit == Init /\ l = 1

TraceNext ==
    \/ /\ l <= Len(TraceLog)
       /\ \/ TJoinRecvSpec \/ TJoinWriteName \/ TJoinLoadDone \/ TJoinCleanupRemove \/ TJoinCleanupDone
          \/ TViewPick \/ TViewDecide
          \/ TCkBoundary \/ TCkSeqExpand \/ TCkSeqDue \/ TCkLevelEnd \/ TCkPartBegin
          \/ TCkWorkerExpand \/ TCkPartMerge \/ TCkGivenExpand \/ TCkPartEnd
          \/ TCkLevelEndParts \/ TCkLevelEndCheckpoint
          \/ TCkCpOpen \/ TCkCpWriteBody \/ TCkCpWriteSums \/ TCkCpClose \/ TCkCpRename
          \/ TCkCpWriteFails \/ TCkCrash \/ TCkRecover
          \/ TTlRead \/ TTlOpen \/ TTlWrite \/ TTlStageFails \/ TTlRename \/ TTlRemove \/ TTlCrash
          \/ TBkTest \/ TBkReturn \/ TBkPrepare \/ TBkRename \/ TBkRmEntry \/ TBkRmDir \/ TBkSignal
    \/ /\ l > Len(TraceLog)          \* the trace is consumed: stutter
       /\ UNCHANGED <<vars, l>>

TraceSpec == TraceInit /\ [][TraceNext]_<<vars, l>> /\ WF_<<vars, l>>(TraceNext)

\* Without this the run reports no error even if `l` never advances.  The weak
\* fairness of TraceSpec is what makes it fail when the trace is not consumed.
TraceMatched == <>(l > Len(TraceLog))

(*************************** invariants for traces **************************)
\* Safety invariants that every real, fault-free execution satisfies.  The
\* defect probes (ViewVerdictSound, NoLostTemp under a shared temp name) and
\* the fault-injection ones (MC*) are left out: a trace of the defect is
\* meant to show it, and the model checker finds it from MC_hunt_*.cfg.
TraceTypeOK ==
    /\ jpc \in {"off", "recv", "loop", "clean", "done"}
    /\ vph \in {"off", "pick", "picked", "decided"}
    /\ ck.nst \in Nat /\ ck.exp \in Nat /\ ck.gen \in Nat
    /\ tst \in [Procs -> {"off", "run", "done", "died", "killed"}]
    /\ bkst \in [Procs -> {"off", "start", "prepare", "rename", "have", "ret", "rm",
                           "done", "died", "killed", "segv"}]

=============================================================================
