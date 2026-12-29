------------------------------ MODULE FpStop ------------------------------
(*
 * Scenario 2: -fpstop stop, checkpoint and -recover (manyan.c 21285-21400,
 * 35138-35420, 36325-36375).
 *
 * One checking process over the abstract graph (Graph.tla).  The in-memory
 * fingerprint set holds Room-1 states (fp_full 21292: (count+1)*2 >= fp_cap,
 * Room = fp_cap/2).  A run may be followed by a -recover run (fpRun = 2) with a
 * different Room.  The checkpoint is the file `checkpoint`; its writing is two
 * steps (checkpoint.tmp, rename 35203).
 *
 * WorkersOn models the -workers merge: the level is expanded by workers and
 * merged by the search (merge_state 32958), checkpoint_due only at a level end
 * (33075 expand_level path, 36356); run_level checks fp_full first (33026).
 * The single process checks a due point every Stride states (idx % 256, 36352).
 *)
EXTENDS Integers, Sequences, FiniteSets, Graph

CONSTANTS
    Room1, Room2,   \* fp_cap/2 of the first run and of the -recover run; 0 = tiny -fpmem (D-10)
    Stride,         \* 256 in the code: states between due points of a level
    WorkersOn,      \* TRUE: -workers N, merge + level-end checkpoints
    Groups          \* nprint_groups && !groups_for_coverage: Print graphs are built (35248)

VARIABLES
    fpPc,       \* "init" "expand_next" "expanding" "after_state" "ckpt_tmp" "ckpt_rename"
                \* "stopped" "done" "spin" "recovering" "restore"
    fpStatus,   \* "running" "ok" "full" (123) "err" (255) "killed"
    fpRun,      \* 1, or 2 after -recover
    fpOrder,    \* states in state-number order (the store); the fingerprint set holds these
    fpDep,      \* depth of each state (level_at is derived from it)
    fpExp,      \* expanded: first state not yet expanded (32135: set as expansion starts)
    fpGen,      \* generated
    fpSeen,     \* fp_seen (35231)
    fpCur,      \* state being expanded
    fpRest,     \* its successors still to look at
    fpRep,      \* last printed counts
    ckpt,       \* the checkpoint file, or NoCkpt
    ckptTmp,    \* checkpoint.tmp, or NoCkpt
    fpRec,      \* recover's insert loop progress (35328)
    fpDue,      \* checkpoint_due calls so far
    fpDisk      \* a precautionary write failed (disk full)

fpVars == <<fpPc, fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep,
            ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

NoCkpt == [none |-> TRUE]
NoRep == [none |-> TRUE]
Max(S) == IF S = {} THEN 0 ELSE CHOOSE m \in S : \A x \in S : x <= m
MaxD(dep) == Max({dep[i] : i \in 1..Len(dep)})
Rm == IF fpRun = 1 THEN Room1 ELSE Room2
SetOf(seq) == {seq[i] : i \in 1..Len(seq)}
Snapshot == [order |-> fpOrder, dep |-> fpDep, exp |-> fpExp, gen |-> fpGen]
Counts(kind) == [kind |-> kind, distinct |-> Len(fpOrder), generated |-> fpGen,
                 queue |-> Len(fpOrder) - fpExp, depth |-> MaxD(fpDep)]

\* fp_full 21292
FpFull == Rm > 0 /\ Len(fpOrder) + 1 >= Rm
\* the second probe of a one-slot compact set never ends (D-10, 21389-21401, 20972)
FpSpins == Rm = 0 /\ Len(fpOrder) >= 1

FpInit ==
    /\ fpPc = "init" /\ fpStatus = "running" /\ fpRun = 1
    /\ fpOrder = <<>> /\ fpDep = <<>> /\ fpExp = 0 /\ fpGen = 0 /\ fpSeen = 0
    /\ fpCur = 0 /\ fpRest = {} /\ fpRep = NoRep
    /\ ckpt = NoCkpt /\ ckptTmp = NoCkpt /\ fpRec = 0 /\ fpDue = 0 /\ fpDisk = FALSE

\* fp_insert(idx) 21385-21401 for a new state t of depth d, on the success path
\* `Insert` gives the new variables, `Overflow` the stop (21361-21367, 123).
InsertOk(t, d) ==
    /\ fpOrder' = Append(fpOrder, t) /\ fpDep' = Append(fpDep, d)
Overflow ==
    /\ fpPc' = "stopped" /\ fpStatus' = "full"
    /\ fpRep' = Counts("stop")           \* print_counts(nstates - expanded) 21366
    /\ UNCHANGED <<fpOrder, fpDep>>

\* ---------------------------------------------------------------------------
\* The initial states, then the expansion loop (36325-36360)
\* ---------------------------------------------------------------------------
InitInsert(s) ==
    /\ fpPc = "init" /\ s \in Init0 /\ s \notin SetOf(fpOrder)
    /\ fpGen' = fpGen + 1
    /\ IF FpSpins THEN /\ fpPc' = "spin" /\ UNCHANGED <<fpOrder, fpDep, fpStatus, fpRep>>
       ELSE IF FpFull THEN /\ Overflow
            ELSE /\ InsertOk(s, 1) /\ UNCHANGED <<fpPc, fpStatus, fpRep>>
    /\ UNCHANGED <<fpRun, fpExp, fpSeen, fpCur, fpRest, ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

InitDone ==
    /\ fpPc = "init" /\ Init0 \subseteq SetOf(fpOrder)
    /\ fpPc' = "expand_next"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep,
                   ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

\* the level of the state about to be expanded is the first one not expanded
AtLevelStart == fpExp = 0 \/ (fpExp < Len(fpOrder) /\ fpDep[fpExp + 1] > fpDep[fpExp])

\* 33026 run_level: `if (job == EXPAND && fp_full()) fp_overflow()` before a level's workers
\* 36340: expand_state(idx) -> expand_one 32135: expanded = idx + 1, then the successors
ExpandBegin ==
    /\ fpPc = "expand_next" /\ fpExp < Len(fpOrder)
    /\ IF WorkersOn /\ AtLevelStart /\ FpFull
          THEN /\ Overflow /\ UNCHANGED <<fpExp, fpCur, fpRest>>
          ELSE /\ fpPc' = "expanding" /\ fpCur' = fpExp + 1 /\ fpExp' = fpExp + 1
               /\ fpRest' = Succ[fpOrder[fpExp + 1]]
               /\ UNCHANGED <<fpOrder, fpDep, fpRep>>
    /\ UNCHANGED <<fpGen, fpSeen, fpRun, ckpt, ckptTmp, fpRec, fpDue, fpDisk>>
    /\ IF WorkersOn /\ AtLevelStart /\ FpFull THEN fpStatus' = "full" ELSE UNCHANGED fpStatus

\* one successor t: generated++ (merge_found 32942), new -> fp_insert (21385)
ExpandSucc(t) ==
    /\ fpPc = "expanding" /\ t \in fpRest
    /\ fpRest' = fpRest \ {t}
    /\ fpGen' = fpGen + 1
    /\ IF t \in SetOf(fpOrder)
          THEN UNCHANGED <<fpPc, fpStatus, fpRep, fpOrder, fpDep>>
          ELSE IF FpSpins THEN /\ fpPc' = "spin" /\ UNCHANGED <<fpStatus, fpRep, fpOrder, fpDep>>
               ELSE IF FpFull
                       THEN /\ Overflow /\ fpStatus' = "full"
                       ELSE /\ InsertOk(t, fpDep[fpCur] + 1) /\ UNCHANGED <<fpPc, fpStatus, fpRep>>
    /\ UNCHANGED <<fpRun, fpExp, fpSeen, fpCur, ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

ExpandEnd ==
    /\ fpPc = "expanding" /\ fpRest = {}
    /\ fpPc' = "after_state"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep,
                   ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

LevelEnds == IF fpExp >= Len(fpOrder) \/ fpExp + 1 > Len(fpDep) THEN TRUE ELSE fpDep[fpExp + 1] > fpDep[fpExp]
StrideDue == (fpExp % Stride = 0)

\* no due point here: loop on (36352: only every Stride-th state, and a level end is one)
NoDuePoint ==
    /\ fpPc = "after_state" /\ ~LevelEnds /\ (WorkersOn \/ ~StrideDue)
    /\ fpPc' = "expand_next"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep,
                   ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

\* checkpoint_due(next) 35245-35256, with fp_nearly_full 35235-35242 (fp_seen := nstates)
NearlyFull(added) == added > 0 /\ Rm - Len(fpOrder) < 2 * added
CheckpointDue ==
    /\ fpPc = "after_state" /\ (LevelEnds \/ (~WorkersOn /\ StrideDue))
    /\ fpDue' = fpDue + 1
    /\ fpSeen' = Len(fpOrder)
    /\ IF Groups \/ ~NearlyFull(Len(fpOrder) - fpSeen)     \* 35248: returns before writing
          THEN fpPc' = "expand_next"
          ELSE fpPc' = "ckpt_tmp"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpCur, fpRest, fpRep,
                   ckpt, ckptTmp, fpRec, fpDisk>>

\* checkpoint_write 35138-35205: the whole state to checkpoint.tmp ...
CkptWriteTmp ==
    /\ fpPc = "ckpt_tmp"
    /\ ckptTmp' = Snapshot /\ fpPc' = "ckpt_rename"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep,
                   ckpt, fpRec, fpDue, fpDisk>>

\* ... then rename(tmp, path) (35203), atomic
CkptRename ==
    /\ fpPc = "ckpt_rename"
    /\ ckpt' = ckptTmp /\ ckptTmp' = NoCkpt /\ fpPc' = "expand_next"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep,
                   fpRec, fpDue, fpDisk>>

\* 35203: the write or the rename fails (full disk): "cannot write", stop(MANYAN_ERROR) = 255
CkptWriteFails ==
    /\ fpPc \in {"ckpt_tmp", "ckpt_rename"}
    /\ fpPc' = "stopped" /\ fpStatus' = "err" /\ fpDisk' = TRUE
    /\ UNCHANGED <<fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep, ckpt, ckptTmp,
                   fpRec, fpDue>>

\* 36362-36373: nothing left to expand: report_success, the checkpoint is deleted
FinishOk ==
    /\ fpPc = "expand_next" /\ fpExp = Len(fpOrder)
    /\ fpPc' = "done" /\ fpStatus' = "ok"
    /\ fpRep' = Counts("final")
    /\ UNCHANGED <<fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, ckpt, ckptTmp, fpRec,
                   fpDue, fpDisk>>

\* ---------------------------------------------------------------------------
\* -recover (35285-35420), a new process: nstates = expanded = fp_seen = 0 (35938)
\* ---------------------------------------------------------------------------
StartRecover ==
    /\ fpPc = "stopped" /\ fpRun = 1 /\ ckpt # NoCkpt
    /\ fpRun' = 2 /\ fpPc' = "recovering" /\ fpStatus' = "running"
    /\ fpOrder' = <<>> /\ fpDep' = <<>> /\ fpExp' = 0 /\ fpGen' = 0 /\ fpSeen' = 0
    /\ fpCur' = 0 /\ fpRest' = {} /\ fpRep' = NoRep /\ fpRec' = 0
    /\ UNCHANGED <<ckpt, ckptTmp, fpDue, fpDisk>>

\* 35328: for (...; state_count() < h.nstates; ...) fp_insert(nstates): may overflow
\* BEFORE generated, max_depth, expanded and level_at are restored (35399-35402) (D-8)
RecoverInsert ==
    /\ fpPc = "recovering" /\ Len(fpOrder) < Len(ckpt.order)
    /\ IF FpFull
          THEN /\ Overflow /\ fpStatus' = "full"
          ELSE /\ fpOrder' = Append(fpOrder, ckpt.order[Len(fpOrder) + 1])
               /\ UNCHANGED <<fpPc, fpDep, fpStatus, fpRep>>
    /\ UNCHANGED <<fpRun, fpExp, fpGen, fpSeen, fpCur, fpRest, ckpt, ckptTmp, fpRec, fpDue, fpDisk>>

\* 35329-35402: level_at, max_depth, generated, expanded restored
RecoverRestore ==
    /\ fpPc = "recovering" /\ Len(fpOrder) = Len(ckpt.order)
    /\ fpDep' = ckpt.dep /\ fpExp' = ckpt.exp /\ fpGen' = ckpt.gen
    /\ fpPc' = "expand_next"
    /\ UNCHANGED <<fpStatus, fpRun, fpOrder, fpSeen, fpCur, fpRest, fpRep, ckpt, ckptTmp, fpRec,
                   fpDue, fpDisk>>

\* ---------------------------------------------------------------------------
\* Faults
\* ---------------------------------------------------------------------------
\* SIGKILL / power loss at any step: checkpoint.tmp may be left, `checkpoint` is as it was
FpCrash ==
    /\ fpPc \notin {"stopped", "done", "init"}
    /\ fpPc' = "stopped" /\ fpStatus' = "killed"
    /\ UNCHANGED <<fpRun, fpOrder, fpDep, fpExp, fpGen, fpSeen, fpCur, fpRest, fpRep, ckpt, ckptTmp,
                   fpRec, fpDue, fpDisk>>

FpNext ==
    \/ \E s \in Init0 : InitInsert(s)
    \/ InitDone \/ ExpandBegin \/ ExpandEnd \/ NoDuePoint \/ CheckpointDue \/ CkptWriteTmp
    \/ CkptRename \/ FinishOk \/ RecoverInsert \/ RecoverRestore
    \/ \E t \in St : ExpandSucc(t)
FpFault == FpCrash \/ CkptWriteFails \/ StartRecover
FpAll == FpNext \/ FpFault

\* ---------------------------------------------------------------------------
\* Invariants and properties (brief 5)
\* ---------------------------------------------------------------------------
FpTypeOK ==
    /\ fpStatus \in {"running", "ok", "full", "err", "killed"}
    /\ Len(fpOrder) = Len(fpDep) \/ (fpRun = 2 /\ fpDep = <<>>)
    /\ SetOf(fpOrder) \subseteq Reach
    /\ Len(fpOrder) = Cardinality(SetOf(fpOrder))

\* what the run really has: the restored counters, or the checkpoint's while recover inserts
TruthGen == IF fpPc = "recovering" /\ fpRep # NoRep THEN ckpt.gen ELSE fpGen
\* a stop prints the counters of the run, also inside recover() (D-8)
StopCountsAreOfTheRun ==
    (fpStatus = "full" /\ fpRep # NoRep)
      => /\ fpRep.generated = IF fpRun = 2 /\ Len(fpDep) < Len(ckpt.dep) THEN ckpt.gen ELSE fpRep.generated
         /\ fpRep.depth = IF fpRun = 2 /\ Len(fpDep) < Len(ckpt.dep) THEN MaxD(ckpt.dep) ELSE fpRep.depth

\* a resumed run reports what an uninterrupted one does
ResumedEqualsUninterrupted ==
    fpStatus = "ok" => /\ fpRep.distinct = Cardinality(Reach)
                       /\ fpRep.generated = PlainGenerated
                       /\ fpRep.depth = PlainDepth

\* -fpstop stops with 123 only with a checkpoint to go on from, once a due point has passed
\* (manual.md:140: "a checkpoint is written, with or without -checkpoint")
CheckpointBeforeFull ==
    (fpStatus = "full" /\ fpRun = 1 /\ fpDue > 0 /\ ~fpDisk) => ckpt # NoCkpt

\* checkpoint is a complete picture of some earlier point: every expanded state's
\* successors are held, and what it says is expanded is a prefix
CheckpointAtomic ==
    ckpt # NoCkpt =>
        /\ ckpt.exp <= Len(ckpt.order)
        /\ \A i \in 1..ckpt.exp : Succ[ckpt.order[i]] \subseteq SetOf(ckpt.order)
        /\ Len(ckpt.order) = Len(ckpt.dep)

\* liveness: with any -fpmem the search reaches a verdict or stops (D-10 spins)
FpSetProgress == <>(fpPc \in {"stopped", "done"})
=============================================================================
