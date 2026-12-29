------------------------------- MODULE MC -------------------------------
(*
 * Model-checking wrapper of base.tla: every fault-injection action carries a
 * counter (bounded); reactive and normal steps are never bounded.  The
 * function-valued constants of Graph / Partitions / Tlasm are chosen here from
 * small scenario names so that a .cfg only sets scalars.
 *
 * Faults bounded: worker stall, worker crash, limit stop, late HELLO (Partitions);
 * process crash, failed precautionary write, -recover (FpStop); worker death,
 * search death, error report in a level, cancel, timeout, signals (Workers);
 * tlasm process crash.
 *)
EXTENDS base, TLC

CONSTANTS s1, s2, s3, s4, s5, dA, dB, dX, t1, t2

CONSTANTS
    GraphScen,    \* "diamond" | "chain"
    PartScen,     \* "clean" | "unclean_error" | "unclean_ok"
    TlScen,       \* "lost" | "fail" | "attr" | "case"
    MaxStall, MaxCrash, MaxLimit, MaxLate,
    MaxFpCrash, MaxDisk, MaxRecover,
    MaxWDie, MaxSDie, MaxReport, MaxCancel, MaxTimeUp, MaxTlCrash

VARIABLE mc    \* counters of the injected faults
mcVars == <<vars, mc>>

\* ---------------------------------------------------------------------------
\* Scenario-dependent constants
\* ---------------------------------------------------------------------------
MCSt == IF GraphScen = "chain" THEN {s1, s2, s3, s4} ELSE {s1, s2, s3, s4, s5}
MCInit0 == {s1}
MCSucc ==
    IF GraphScen = "chain"
       THEN [s \in MCSt |-> CASE s = s1 -> {s2} [] s = s2 -> {s3} [] s = s3 -> {s4} [] s = s4 -> {}]
       ELSE [s \in MCSt |-> CASE s = s1 -> {s2, s3} [] s = s2 -> {s4} [] s = s3 -> {s4, s5}
                              [] s = s4 -> {s5} [] s = s5 -> {}]
\* part_of(fp): a mixed split, both partitions get states of every level
MCOwner == [s \in MCSt |-> IF s \in {s1, s3, s5} THEN 1 ELSE 2]
MCUnclean == CASE PartScen = "unclean_error" -> {s4} [] PartScen = "unclean_ok" -> {s3} [] OTHER -> {}
MCViolating == IF PartScen = "unclean_error" THEN {s4} ELSE {}

\* tlasm universe (Tlasm.tla): dA has A.tla; dB has B.tla and Z.cfg (D-19's blocked file)
MCDeps == {dA, dB}
MCNameSeq == IF TlScen = "case" THEN <<"Foo.tla", "foo.tla">> ELSE <<"A.tla", "B.tla", "Z.cfg">>
MCFilesOf ==
    IF TlScen = "case" THEN [d \in {dA, dB} |-> IF d = dA THEN {"Foo.tla"} ELSE {"foo.tla"}]
    ELSE [d \in {dA, dB} |-> IF d = dA THEN {"A.tla"} ELSE {"B.tla", "Z.cfg"}]
MCFileDep ==
    IF TlScen = "case" THEN [n \in {"Foo.tla", "foo.tla"} |-> IF n = "Foo.tla" THEN dA ELSE dB]
    ELSE [n \in {"A.tla", "B.tla", "Z.cfg"} |-> IF n = "A.tla" THEN dA ELSE dB]
MCHasAttr == [d \in {dA, dB} |-> TlScen = "attr"]
MCExportIgnored ==
    [d \in {dA, dB} |-> IF TlScen = "attr" /\ d = dB THEN {"attr", "Z.cfg"} ELSE {}]
MCDirInTheWay == IF TlScen = "fail" THEN {"Z.cfg"} ELSE {}
MCCaseFold == TlScen = "case"
MCFold == IF TlScen = "case"
             THEN [n \in {"Foo.tla", "foo.tla"} |-> "foo.tla"]
             ELSE [n \in {"A.tla", "B.tla", "Z.cfg"} |-> n]
MCIsTla == IF TlScen = "case" THEN [n \in {"Foo.tla", "foo.tla"} |-> TRUE]
           ELSE [n \in {"A.tla", "B.tla", "Z.cfg"} |-> n # "Z.cfg"]
\* "lost": two concurrent -add; "fail": one -sync of both; "case": -add over a stray foo.tla
MCTask ==
    CASE TlScen = "lost" -> [p \in {t1, t2} |-> [kind |-> "add", dep |-> IF p = t1 THEN dA ELSE dB]]
      [] TlScen = "fail" -> [p \in {t1, t2} |-> [kind |-> "add", dep |-> IF p = t1 THEN dA ELSE dB]]
      [] OTHER -> [p \in {t1, t2} |-> [kind |-> "add", dep |-> dA]]
MCInitD == IF TlScen = "case" THEN {[spell |-> "foo.tla", dep |-> dX]} ELSE {}

MCBudget == DefaultBudget(All)      \* memory_budget when -memory is not given (55846-55850)

\* ---------------------------------------------------------------------------
\* Counter-bounded fault wrappers
\* ---------------------------------------------------------------------------
Bump(f) == mc' = [mc EXCEPT ![f] = @ + 1]
Room(f, max) == mc[f] < max

MCInit == Init /\ mc = [stall |-> 0, crash |-> 0, limit |-> 0, late |-> 0, fpcrash |-> 0, disk |-> 0,
                        recover |-> 0, wdie |-> 0, sdie |-> 0, report |-> 0, cancel |-> 0,
                        timeup |-> 0, tlcrash |-> 0]

MCPtFault ==
    /\ "part" \in Subsystems
    /\ \/ Room("stall", MaxStall) /\ (\E k \in Parts : WorkerStall(k)) /\ Bump("stall")
       \/ Room("crash", MaxCrash) /\ (\E k \in Parts : WorkerCrash(k)) /\ Bump("crash")
       \/ Room("limit", MaxLimit) /\ CoordLimit /\ Bump("limit")
       \/ Room("late", MaxLate) /\ CoordDropLateHello /\ Bump("late")
    /\ UNCHANGED <<fpVars, wkVars, mwVars, tlVars>>

MCFpFault ==
    /\ "fp" \in Subsystems
    /\ \/ Room("fpcrash", MaxFpCrash) /\ FpCrash /\ Bump("fpcrash")
       \/ Room("disk", MaxDisk) /\ CkptWriteFails /\ Bump("disk")
       \/ Room("recover", MaxRecover) /\ StartRecover /\ Bump("recover")
    /\ UNCHANGED <<ptVars, wkVars, mwVars, tlVars>>

MCWkFault ==
    /\ "wk" \in Subsystems
    /\ \/ Room("wdie", MaxWDie) /\ (\E w \in Wrk : WDie(w)) /\ Bump("wdie")
       \/ Room("sdie", MaxSDie) /\ SDie /\ Bump("sdie")
       \/ Room("report", MaxReport) /\ SReportInLevel /\ Bump("report")
       \/ Room("cancel", MaxCancel) /\ (CancelCas \/ SignalCancelHandler) /\ Bump("cancel")
       \/ CancelStore /\ UNCHANGED mc                 \* step 2 of a cancel already started
       \/ Room("timeup", MaxTimeUp) /\ TimeElapses /\ Bump("timeup")
       \/ (\E p \in Procs : SignalPlain(p)) /\ UNCHANGED mc     \* bounded by MaxSig inside
    /\ UNCHANGED <<ptVars, fpVars, mwVars, tlVars>>

MCTlCrash ==
    /\ "tl" \in Subsystems /\ Room("tlcrash", MaxTlCrash)
    /\ (\E p \in TlProcs : TlCrash(p)) /\ Bump("tlcrash")
    /\ UNCHANGED <<ptVars, fpVars, wkVars, mwVars>>

\* normal and reactive steps: not bounded
MCPartCoord == "part" \in Subsystems /\ PtCoordinator /\ UNCHANGED <<mc, fpVars, wkVars, mwVars, tlVars>>
MCPartWorker(k) == "part" \in Subsystems /\ PtWorker(k) /\ UNCHANGED <<mc, fpVars, wkVars, mwVars, tlVars>>
MCFpStep == "fp" \in Subsystems /\ FpNext /\ UNCHANGED <<mc, ptVars, wkVars, mwVars, tlVars>>
MCWkProc(p) == "wk" \in Subsystems /\ (WkProc(p) \/ (p = S /\ (WkSearch \/ WkEnv))) /\ UNCHANGED <<mc, ptVars, fpVars, mwVars, tlVars>>
MCWkInput == "wk" \in Subsystems /\ WkInput /\ UNCHANGED <<mc, ptVars, fpVars, mwVars, tlVars>>
MCMwStep == "mw" \in Subsystems /\ MwNext /\ UNCHANGED <<mc, ptVars, fpVars, wkVars, tlVars>>
MCTlProc(p) == "tl" \in Subsystems /\ TlProc(p) /\ UNCHANGED <<mc, ptVars, fpVars, wkVars, mwVars>>

MCNext ==
    \/ MCPartCoord \/ (\E k \in Parts : MCPartWorker(k))
    \/ MCFpStep \/ MCWkInput \/ (\E p \in Procs : MCWkProc(p)) \/ MCMwStep \/ (\E p \in TlProcs : MCTlProc(p))
    \/ MCPtFault \/ MCFpFault \/ MCWkFault \/ MCTlCrash

MCSpec == MCInit /\ [][MCNext]_mcVars

\* ---------------------------------------------------------------------------
\* Fairness for the _live configurations (liveness-pattern.md): every running
\* process takes the non-fault steps it has (the OS schedules it; manyan.c
\* 33158 dist_poll / 32989 worker_said loops); faults get none.  A stalled
\* worker has no enabled step, which is the point of a stall.
\* ---------------------------------------------------------------------------
Fairness ==
    /\ WF_mcVars(MCPartCoord)
    /\ \A k \in Parts : WF_mcVars(MCPartWorker(k))
    /\ WF_mcVars(MCFpStep)
    /\ \A p \in Procs : WF_mcVars(MCWkProc(p))
    /\ WF_mcVars(MCMwStep)
    /\ \A p \in TlProcs : WF_mcVars(MCTlProc(p))
LiveSpec == MCSpec /\ Fairness

\* ---------------------------------------------------------------------------
\* Structural constraint and invariants collected for the cfgs
\* ---------------------------------------------------------------------------
MaxChan == 6
ChanConstraint == \A c \in DOMAIN chan : Len(chan[c]) <= MaxChan

\* the three invariants that must hold in every state of the whole model
MCTypeOK == PtTypeOK /\ FpTypeOK /\ WkTypeOK

\* premise checks for the liveness cfgs (run as INVARIANT: TLC must report them violated)
PremiseCoordinatorEnded == ~CoordinatorEnded
PremiseWorkerDead == ~(\E w \in Wrk : ~alive[w])
PremiseCancelAccepted == ~(cancelState = 2 /\ checkPc = "search")
PremiseFinishedOk == cStatus # "ok"
PremiseFpStopped == fpStatus # "full"
PremiseRecovered == ~(fpRun = 2 /\ fpStatus = "ok")
PremiseSearchDead == alive[S]
=============================================================================
