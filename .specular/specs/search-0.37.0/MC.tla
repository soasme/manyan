-------------------------------- MODULE MC --------------------------------
(***************************************************************************)
(* The model-checking spec: base.tla with a counter on every fault action. *)
(* Only the actions that introduce non-determinism are bounded (a worker's *)
(* death, a stalled or leaving peer, a spurious DONE, a kill of the        *)
(* coordinator or of the search, a short write, a cancel, a limit, a       *)
(* signal). What reacts to them (waits, merges, drops, recovery, the       *)
(* end of a check) is never bounded: the interleavings come from the       *)
(* split of the actions in the machines, not from this layer.              *)
(* No SYMMETRY: the search is process 0 and the workers' numbers order     *)
(* their pipes (rd), so a permutation is not an equivalence for D-6/D-9.   *)
(***************************************************************************)
EXTENDS base, TLC

CONSTANTS
    MaxDeaths,     \* SIGKILL/OOM/exit of a forked worker (parts/workers.md 1.6)
    MaxStalls,     \* a joined worker that stops answering (C:32323)
    MaxLeaves,     \* a joined worker that exits or whose connection resets
    MaxSpurious,   \* a DONE for a batch the peer does not hold (C:32258)
    MaxCoordKills, \* the coordinator is killed (then -recover)
    MaxRunKills,   \* the search is killed anywhere in the BFS loop or the checkpoint write
    MaxCkFails,    \* a short write or full disk during checkpoint_write
    MaxCancels,    \* manyan_cancel
    MaxTimeouts,   \* -timeout / -memory
    MaxSignals,    \* SIGINT/TERM/HUP
    MaxSigPipes,   \* SIGPIPE
    MaxSigBus      \* SIGBUS on a full -metadir disk

VARIABLE fc        \* fault counters
mcVars == <<vars, fc>>

MCInit == Init /\ fc = [dth |-> 0, stl |-> 0, lve |-> 0, spu |-> 0, ckl |-> 0, rkl |-> 0, cfl |-> 0, can |-> 0, tmo |-> 0, sig |-> 0, ppe |-> 0, bus |-> 0]

Bump(f) == fc' = [fc EXCEPT ![f] = @ + 1]

MCWorkerDie(w) == fc.dth < MaxDeaths /\ FaultPart(w) /\ Bump("dth")
MCStall(i) == fc.stl < MaxStalls /\ FaultStall(i) /\ Bump("stl")
MCLeave(i) == fc.lve < MaxLeaves /\ FaultLeave(i) /\ Bump("lve")
MCSpurious(i) == fc.spu < MaxSpurious /\ FaultSpurious(i) /\ Bump("spu")
MCCoordKill == fc.ckl < MaxCoordKills /\ FaultCoordKill /\ Bump("ckl")
MCRunKill == fc.rkl < MaxRunKills /\ FaultRunKill /\ Bump("rkl")
MCCkFail == fc.cfl < MaxCkFails /\ FaultRunCkFail /\ Bump("cfl")
MCCancel == fc.can < MaxCancels /\ FaultEndCancel /\ Bump("can")
MCTimeout == fc.tmo < MaxTimeouts /\ FaultEndTimeout /\ Bump("tmo")
MCSignal == fc.sig < MaxSignals /\ FaultEndSignal /\ Bump("sig")
MCSigPipe == fc.ppe < MaxSigPipes /\ FaultEndSigPipe /\ Bump("ppe")
MCSigBus == fc.bus < MaxSigBus /\ FaultEndSigBus /\ Bump("bus")

MCNext ==
    \/ NextNormal /\ UNCHANGED fc
    \/ \E w \in Workers : MCWorkerDie(w)
    \/ \E i \in Peers : MCStall(i) \/ MCLeave(i) \/ MCSpurious(i)
    \/ MCCoordKill \/ MCRunKill \/ MCCkFail
    \/ MCCancel \/ MCTimeout \/ MCSignal \/ MCSigPipe \/ MCSigBus

MCSpec == MCInit /\ [][MCNext]_mcVars

(* Liveness: weak fairness of each process's own non-fault steps (a forked worker runs while it has a step; the
   search loop runs; the OS delivers pipe bytes and TCP frames). Never on a fault, never on an event of the world
   that may not come (the stdin byte of a pause, a worker that unstalls). Only the machine that runs. *)
Fairness ==
    IF Focus = "part" THEN PartFair
    ELSE IF Focus = "dist" THEN DistFair
    ELSE IF Focus = "run" THEN RunFair
    ELSE IF Focus = "end" THEN EndFair
    ELSE TRUE
LiveSpec == MCInit /\ [][MCNext]_mcVars /\ Fairness

-----------------------------------------------------------------------------
(* ---- the instances of the hunts ---- *)

Id1 == [s \in {1, 2} |-> 1]
\* every combination of the small level: known/bad successor, an error, deadlock, view, an invariant that cannot run in a worker
CasesGeneric ==
    {MkCase(<<<<1>>, <<1, 2>>, <<2>>>>, Id2, kk, bb, ee, dd, vv, FALSE, FALSE, ii, {}) :
        kk \in {{}, {2}}, bb \in {{}, {2}}, ee \in {{}, {3}}, dd \in BOOLEAN, vv \in BOOLEAN, ii \in BOOLEAN}
\* the same without an invariant that cannot run in a worker (which makes D-3 hide the other properties)
CasesGenericClean ==
    {MkCase(<<<<1>>, <<1, 2>>, <<2>>>>, Id2, kk, bb, ee, dd, vv, FALSE, FALSE, FALSE, {}) :
        kk \in {{}, {2}}, bb \in {{}, {2}}, ee \in {{}, {3}}, dd \in BOOLEAN, vv \in BOOLEAN}
\* D-2: the search finds an error in the last state of a part whose first states a worker expanded cleanly
CasesPrinted == {MkCase(<<<<1>>, <<2>>, <<1>>>>, Id2, {}, {}, {3}, FALSE, FALSE, FALSE, FALSE, FALSE, {}),
                 MkCase(<<<<1>>, <<2>>, <<1>>>>, Id2, {}, {}, {}, TRUE, FALSE, FALSE, FALSE, FALSE, {})}
\* D-3: two states reach one claim whose invariant cannot run in a worker
CasesEffects == {MkCase(<<<<1>>, <<1>>, <<2>>>>, Id2, {}, {}, {}, FALSE, FALSE, FALSE, FALSE, TRUE, {})}
\* D-4: an invariant on the initial states sets a register a guard of Next reads
CasesInitRegs == {MkCase(<<<<1>>, <<2>>, <<>>>>, Id2, {}, {}, {}, FALSE, FALSE, TRUE, TRUE, FALSE, {})}
\* claims taken over under VIEW/SYMMETRY: every successor is one class
CasesView == {MkCase(<<<<1>>, <<2>>, <<2, 1>>>>, Id1, {}, {}, {}, FALSE, TRUE, FALSE, FALSE, FALSE, {}),
              MkCase(<<<<2>>, <<1>>, <<1>>>>, Id1, {}, {2}, {}, FALSE, TRUE, FALSE, FALSE, FALSE, {})}
\* D-6: five states in three batches; the error of state 1 returns the merge early; the batch of states 3-4 reaches the
\* class that state 5 (the last batch) claimed, so a worker spins on a claim whose writer may die
CasesHang == {MkCase(<<<<1>>, <<1>>, <<2>>, <<1>>, <<1>>>>, Id1, {}, {}, {1}, FALSE, TRUE, FALSE, FALSE, FALSE, {})}
\* a plain level for the death and the pipe hunts
CasesPlain == {MkCase(<<<<1>>, <<1, 2>>, <<2>>>>, Id2, {}, {}, {}, FALSE, FALSE, FALSE, FALSE, FALSE, {})}
\* the compiled code of a form loses the error of state 2 (the evaluator twin of D-41)
CasesJit == {MkCase(<<<<1>>, <<2>>, <<1>>>>, Id2, {}, {}, {2}, FALSE, FALSE, FALSE, FALSE, FALSE, {2})}

\* instances of the run machine
RunLevelsShort == <<2, 3, 4>>
\* with LiveMin = 4 and LiveViolAt = 7: the first prefix check (5 states) holds no counterexample, the final check reports it after 11;
\* a run that forgot live_checked checks again at 7 and reports it there (D-19)
RunLevelsLive == <<2, 3, 2, 4>>
RunFields == {"expanded", "regs", "tlc_met", "picked"}
\* what checkpoint_write keeps in the analysed source: not live_checked (D-19), tlc_met (D-20), picked_explored (D-21)
RunCkCode == {"expanded", "regs"}
RunCkAll == RunFields \cup {"live_checked"}
\* one field missing at a time, to tell the defects apart
RunCkNoLiveChecked == RunFields                       \* D-19
RunCkNoTlcMet == RunCkAll \ {"tlc_met"}               \* D-20
RunCkNoPicked == RunCkAll \ {"picked"}                \* D-21
RunViol == {2, 3}
Doc == {"ok", "12", "13", "75", "124", "125", "130", "143", "255"}   \* docs/manual.md Exit statuses and TLC's
================================================================================
