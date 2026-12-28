-------------------------------- MODULE MC --------------------------------
(***************************************************************************)
(* Model checking wrapper of base.tla: the fault actions are bounded by a  *)
(* counter each, the reactive actions are not.  The five components share *)
(* no variable, so a cfg turns on one of them (`Components`): running two  *)
(* together only multiplies the states by an interleaving of independent   *)
(* steps.                                                                  *)
(***************************************************************************)
EXTENDS base

CONSTANTS
    MaxJoinWriteFail,   \* join: fwrite / fclose of a received file fails
    MaxCkCrash,         \* ckpt: the checking process is killed
    MaxCkWriteFail,     \* ckpt: a write of the checkpoint fails
    MaxPowerLoss,       \* ckpt: the machine stops with the renamed file unwritten
    MaxTlStageFail,     \* tlasm: fopen or fwrite of a staged file fails
    MaxTlCrash,         \* tlasm: a process is killed
    MaxBkSignal         \* bk: a process gets SIGINT / SIGTERM

VARIABLE faults
mcvars == <<vars, faults>>

Fresh == [jw |-> 0, ckcrash |-> 0, ckwf |-> 0, power |-> 0, tlsf |-> 0, tlcrash |-> 0, bksig |-> 0]

(********************* configuration values as operators ********************)
MCNewPer == [k \in 0..(NLevels - 1) |-> CASE k = 0 -> 2 [] k = 1 -> 1 [] OTHER -> 0]
MCGenPer == [k \in 0..(NLevels - 1) |-> CASE k = 0 -> 3 [] k = 1 -> 2 [] OTHER -> 1]
\* A first level of many successors per state: with a small table, workers give back.
MCNewPerWide == [k \in 0..(NLevels - 1) |-> CASE k = 0 -> 5 [] k = 1 -> 1 [] OTHER -> 0]
MCGenPerWide == [k \in 0..(NLevels - 1) |-> CASE k = 0 -> 6 [] k = 1 -> 2 [] OTHER -> 1]
MCVictims == {<<SLASH, 2>>}                 \* "/a"
MCTlSame == [p \in Procs |-> "g1"]
MCTlDiffer == [p \in Procs |-> IF p = "p1" THEN "g1" ELSE "g2"]
MCBkSame == [p \in Procs |-> "B"]
MCBkDiffer == [p \in Procs |-> IF p = "p1" THEN "A" ELSE "B"]

(****************************** wrappers *********************************)
MCJoinWriteFail ==
    /\ faults.jw < MaxJoinWriteFail
    /\ JoinWriteName(FALSE)
    /\ faults' = [faults EXCEPT !.jw = @ + 1]

MCCkCrash ==
    /\ faults.ckcrash < MaxCkCrash
    /\ CkCrash
    /\ faults' = [faults EXCEPT !.ckcrash = @ + 1]

MCCkCpWriteFails ==
    /\ faults.ckwf < MaxCkWriteFail
    /\ CkCpWriteFails
    /\ faults' = [faults EXCEPT !.ckwf = @ + 1]

MCCkPowerLoss ==
    /\ faults.power < MaxPowerLoss
    /\ CkPowerLoss
    /\ faults' = [faults EXCEPT !.power = @ + 1]

MCTlStageFails(p) ==
    /\ faults.tlsf < MaxTlStageFail
    /\ TlStageFails(p)
    /\ faults' = [faults EXCEPT !.tlsf = @ + 1]

MCTlCrash(p) ==
    /\ faults.tlcrash < MaxTlCrash
    /\ TlCrash(p)
    /\ faults' = [faults EXCEPT !.tlcrash = @ + 1]

MCBkSignal(p) ==
    /\ faults.bksig < MaxBkSignal
    /\ BkSignal(p)
    /\ faults' = [faults EXCEPT !.bksig = @ + 1]

(* Reactive and deterministic actions pass through unbounded. *)
Reactive ==
    /\ \/ JoinRecvSpec \/ JoinWriteName(TRUE) \/ JoinLoadDone \/ JoinCleanupRemove \/ JoinCleanupDone
       \/ ViewPick \/ ViewDecide
       \/ CkBoundary \/ CkSeqExpand \/ CkSeqDue \/ CkLevelEnd \/ CkPartBegin
       \/ (\E i \in 0..(TotalDistinct - 1) : CkWorkerExpand(i))
       \/ CkPartMerge
       \/ (\E i \in 0..(TotalDistinct - 1) : CkGivenExpand(i))
       \/ CkPartEnd \/ CkLevelEndParts \/ CkLevelEndCheckpoint
       \/ CkCpOpen \/ CkCpWriteBody \/ CkCpWriteSums \/ CkCpClose \/ CkCpRename
       \/ CkWriteback \/ CkRecover
       \/ (\E p \in Procs : TlRead(p) \/ TlOpen(p) \/ TlWrite(p) \/ TlRename(p) \/ TlRemove(p))
       \/ (\E p \in Procs : BkTest(p) \/ BkReturn(p) \/ BkPrepare(p) \/ BkRename(p)
                            \/ BkRmEntry(p) \/ BkRmDir(p))
    /\ UNCHANGED faults

MCInit == Init /\ faults = Fresh

MCNext ==
    \/ Reactive
    \/ MCJoinWriteFail
    \/ MCCkCrash \/ MCCkCpWriteFails \/ MCCkPowerLoss
    \/ \E p \in Procs : MCTlStageFails(p) \/ MCTlCrash(p) \/ MCBkSignal(p)

MCSpec == MCInit /\ [][MCNext]_mcvars

(**************************** invariants *********************************)
MCTypeOK ==
    /\ TypeOK
    /\ faults \in [{"jw", "ckcrash", "ckwf", "power", "tlsf", "tlcrash", "bksig"} -> Nat]

\* No process dies of a failed write or of a rename that found no temp file
\* unless a write was made to fail (50972-50983, 51342).
MCNoSpuriousWriteFailure ==
    faults.tlsf = 0 => \A p \in Procs : tdied[p] /= "write"
\* No process dies of a removal unless a file cannot be removed.
MCNoSpuriousRemoveFailure ==
    ~Undeletable => \A p \in Procs : tdied[p] /= "remove"

(*************** premises: each is EXPECTED to be violated ***************)
(* A property that holds with its premise unreachable says nothing; each of *)
(* these says "the premise never happens", and TLC must find it happening.  *)
PremiseNoGivenBack == ~(ckpc = "part_give" /\ \E i \in 0..(TotalDistinct - 1) : pt.st[i] = "given")
PremiseNoPartTwice == ~(ckpc = "part_begin" /\ pt.at > pt.lo)
PremiseNoRecoveredDone == ~(ckpc = "done" /\ faults.ckcrash > 0)
PremiseNoRefused == ckpc /= "refused"
PremiseNoMidLevelCheckpoint == ~(ckpc = "cp_open" /\ cw.resume = "seq")
PremiseNoDone == ckpc /= "done"
PremiseNoJoinDone == jpc /= "done"
PremiseNoTlDone == \A p \in Procs : tst[p] /= "done"
PremiseNoBkDone == \A p \in Procs : bkst[p] /= "done"
PremiseNoTlBothDone == ~(\A p \in Procs : tst[p] = "done")
PremiseNoBkReplace == ~(\E p \in Procs : bkst[p] = "rm")
PremiseNoViewCode == ~(vph = "decided" /\ vres.code)
PremiseNoViewReal == ~(vph = "decided" /\ vres.real)

=============================================================================
