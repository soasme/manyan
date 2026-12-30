--------------------------- MODULE Trace ---------------------------
(***************************************************************************)
(* Trace validation of Manyan's parallel part (PartMachine, Focus "part"). *)
(*                                                                         *)
(* Replays the NDJSON a harness writes from manyan.c against the base      *)
(* spec: every event names an action and the process that took it, and     *)
(* carries the post-state fields of instrumentation-spec.md; each wrapper  *)
(* calls the full base action and compares the post-state field by field. *)
(*                                                                         *)
(* Category A trace form (one linear file): the harness orders the events  *)
(* of the search and of every forked worker by one shared sequence counter *)
(* (an atomic fetch_add in shared memory, taken at the action's own        *)
(* linearization point: the CAS, the store of done, the write to a pipe). *)
(* A part's shape (the case) is the first record, name "Level".            *)
(*                                                                         *)
(* Only the part machine is replayed. The coordinator, the checkpoint,     *)
(* the store and the end-of-check machines are exercised by the MC_hunt   *)
(* cfgs and by the suites (tests/distributed.py, tests/recover_runner.py, *)
(* tests/worker_death.py); instrumentation-spec.md says why.              *)
(***************************************************************************)
EXTENDS base, Json, IOUtils, Sequences, TLC

JsonFile ==
    IF "JSON" \in DOMAIN IOEnv THEN IOEnv.JSON
    ELSE "../traces/trace.ndjson"

AllRecords == TLCEval(SelectSeq(ndJsonDeserialize(JsonFile),
                                LAMBDA x : "tag" \in DOMAIN x /\ x.tag = "trace" /\ "event" \in DOMAIN x))
Header == AllRecords[1].event
TraceLog == TLCEval(SubSeq(AllRecords, 2, Len(AllRecords)))

ASSUME Len(AllRecords) > 1 /\ Header.name = "Level"

\* The level as the harness numbered it: states 1..L in the order of the level, successors as ids, one class id per fingerprint.
TraceNW == Header.nw
TraceB == Header.b
FromSeq(f) == [i \in DOMAIN f |-> f[i]]
SeqSet(s) == {s[i] : i \in DOMAIN s}
TraceCases == {[MkCase([i \in DOMAIN Header.succ |-> Header.succ[i]], FromSeq(Header.fp), SeqSet(Header.known),
                       SeqSet(Header.bad), SeqSet(Header.err), Header.deadlock, Header.view, Header.gate,
                       Header.initSets, Header.invSets, SeqSet(Header.jitDiff)) EXCEPT !.depth = Header.depth]}

VARIABLE l       \* the position in TraceLog
traceVars == <<l>>
logline == TraceLog[l]
ev == logline.event

IsEv(name) == ev.name = name
IsEvP(name, p) == ev.name = name /\ ev.p = p

-----------------------------------------------------------------------------
(* Post-state validation: every field the harness captures at the event, against what the base action left.
   Process-local fields (pc, registers) are exact. Shared ones (nextB, the claim, done) are read under the
   event's own ticket, so they are the value at the linearization point. *)

PrintedTotal == IF printed'.on THEN printed'.total ELSE -1
PostOK(p) ==
    /\ sp' = ev.sp
    /\ nextB' = ev.nextB
    /\ pc'[p] = ev.pc
    /\ regs'[p].cnt = ev.cnt /\ regs'[p].gate = ev.gate
    /\ \A w \in Workers : sview'[w].cnt = ev.sviewCnt[w]
    /\ Len(acc'.added) = ev.accAdded /\ acc'.status = ev.accStatus /\ acc'.generated = ev.accGen
    /\ si' = ev.si /\ sb' = ev.sb
    /\ PrintedTotal = ev.printedTotal
    /\ exitSt' = ev.exit

\* worker_emit's choice at a successor (seen / new / gave up / the end of the state's list / a spin on a WRITING claim)
\* is in the event
LastElem(s) == s[Len(s)]
KindOK(p) ==
    CASE ev.kind \in {"seen", "new"} -> /\ Len(found'[p]) = Len(found[p]) + 1 /\ pc'[p] # "spin"
                                       /\ LastElem(found'[p]).kind = ev.kind
      [] ev.kind = "giveup" -> idx'[p] = idx[p] + 1 /\ k[p] <= Len(Succ(p, idx[p]))
      [] ev.kind = "end" -> idx'[p] = idx[p] + 1 /\ k[p] > Len(Succ(p, idx[p]))
      [] ev.kind = "spin" -> pc'[p] = "spin"
      [] OTHER -> FALSE

\* Events of the search, and of a worker, each one base action, nothing merged or skipped.
Wrap(name, p, action) == IsEvP(name, p) /\ action /\ OnlyPart /\ PostOK(p)

TraceStep ==
    \/ Wrap("InitInvariant", Search, InitInvariant)
    \/ Wrap("InitFork", Search, InitFork)
    \/ Wrap("InitTallies", Search, InitTallies)
    \/ Wrap("FpSpill", Search, FpSpill)
    \/ Wrap("JitLoad", Search, JitLoad)
    \/ Wrap("RunLevelPrologue", Search, RunLevelPrologue)
    \/ Wrap("AliveCheck", Search, AliveCheck)
    \/ Wrap("WriteX", Search, WriteX)
    \/ Wrap("Merge", Search, Merge)
    \/ Wrap("Stop", Search, Stop)
    \/ Wrap("WorkerSaid", Search, WorkerSaid)
    \/ Wrap("Finished", Search, Finished)
    \/ Wrap("WorkersAliveInSearch", Search, WorkersAliveInSearch)
    \/ \E p \in Procs :
         \/ Wrap("Take", p, Take(p))
         \/ Wrap("NextState", p, NextState(p))
         \/ Wrap("Successor", p, Successor(p) /\ KindOK(p))
         \/ Wrap("SpinOwn", p, SpinOwn(p))
         \/ Wrap("Settle1", p, Settle1(p))
         \/ Wrap("Settle2", p, Settle2(p))
    \/ \E w \in Workers :
         \/ Wrap("EndBatches", w, EndBatches(w))
         \/ Wrap("WorkerWake", w, WorkerWake(w))
         \/ Wrap("TalliesOut", w, TalliesOut(w))
         \/ Wrap("TalliesWait", w, TalliesWait(w))
         \/ Wrap("WorkerDie", w, WorkerDie(w))

-----------------------------------------------------------------------------
TraceInit == Init /\ l = 1

TraceNext ==
    \/ l <= Len(TraceLog) /\ TraceStep /\ l' = l + 1
    \/ l > Len(TraceLog) /\ UNCHANGED <<vars, l>>   \* the trace is consumed

TraceSpec == TraceInit /\ [][TraceNext]_<<vars, l>> /\ WF_<<vars, l>>(TraceNext)

\* the whole trace was matched: no action had to be skipped
TraceMatched == <>(l > Len(TraceLog))

TraceView == <<vars, l>>
TraceAlias == [l |-> l, sp |-> sp, nextB |-> nextB, acc |-> acc, regs |-> regs, sview |-> sview, pc |-> pc]
================================================================================
