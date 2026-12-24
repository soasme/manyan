-------------------------------- MODULE base --------------------------------
(***************************************************************************)
(* Manyan's search engine (manyan.c at e1546f5c), as three machines that  *)
(* share nothing but this module.  The constant Focus picks the one that  *)
(* runs; the others keep their initial state.                             *)
(*                                                                         *)
(*  "part"  One level of a parallel search, cut in parts: N-1 forked      *)
(*          workers and the search (the parent, "worker N-1") take        *)
(*          batches, claim new fingerprints in a shared table by CAS,     *)
(*          ranked by state index, settle the claims, and the search      *)
(*          merges the batches in order or expands a state again itself.  *)
(*          With the pipe handshake per part, worker death, the           *)
(*          fingerprint table's spill and re-fork, the JIT loaded by the  *)
(*          parent only, and liveness jobs on workers.                    *)
(*          Brief Scenarios 1, 2, 6, 7, 8.  Category B.                   *)
(*  "dist"  The coordinator (-coordinator) and the workers that join it   *)
(*          over TCP: HELLO/SPEC/READY/BATCH/DONE, two batches held per   *)
(*          worker, in-order merge, drops, silent workers, late joins, a  *)
(*          checkpoint after each batch, kill and -recover.               *)
(*          Brief Scenario 3.  Category A style.                          *)
(*  "run"   The search over levels with its store in two halves (the      *)
(*          search's and the workers'), let_go punching the store with    *)
(*          -metadir, checkpoints (tmp, rename), kill at any point, error *)
(*          ends that remove the run, and -recover into any worker count. *)
(*          Brief Scenarios 4, 5.                                          *)
(*                                                                         *)
(* Every action cites the code it follows.  "C:n" is manyan.c line n.     *)
(***************************************************************************)
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Focus,          \* "part", "dist" or "run"

    \* ---- part --------------------------------------------------------
    NW,             \* forked workers: nworkers - 1 (C:27855 want)
    Cases,          \* a set of levels [succ, known, bad, error, jitDiff]
    B,              \* BATCH, states a batch (C:27287, 32)
    Chunk,          \* CLAIM_CHUNK, claims taken from `claimed` at once (C:27288, 64)
    MaxClaims,      \* max_claims, the claim table's most entries (C:27445)
    MinClaims,      \* the least table run_level is given (C:27904, 4096)
    Growth,         \* growth: successors per state of the level before (C:27311)
    Sym,            \* SYMMETRY or VIEW: every process that reaches a claim owns it (C:27560)
    Job,            \* "EXPAND", or "FPS", a liveness job (C:27297)
    FpCap,          \* -fpmem's table, in states (fp_cap); 0 without -metadir (C:17692)
    JitAgrees,      \* the compiled code computes what the interpreter does
    InvSetsReg,     \* an INVARIANT calls TLCSet: its evaluations are counted

    \* ---- dist --------------------------------------------------------
    NJ,             \* workers that may join (-join processes), 1..NJ
    DLevels,        \* each level: batches; each batch: states; each state: its successors' fps
    DInit,          \* the fingerprints of the initial states
    DSmall,         \* levels under dist_level_min, which the coordinator expands alone (C:29595)

    \* ---- run ---------------------------------------------------------
    RInit,          \* initial states 1..RInit
    RParent,        \* RParent[k]: the parent of state RInit + k, non-decreasing (BFS)
    RParallelMin,   \* PARALLEL_LEVEL (C:27283, 256)
    REvery,         \* the serial loop's let_go/checkpoint period (C:29597, 256)
    RNw0,           \* the first run's worker count
    RMetadir0,      \* the first run's -metadir
    RNwChoices,     \* the worker counts a -recover may use
    RMetadirChoices,\* and -metadir
    UnsavedField    \* the model uses search state a checkpoint does not keep
                    \* (registers, _POSSIBLE counts, coverage, `expanded`: D-29..D-32)

Range(s) == {s[i] : i \in DOMAIN s}
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Max(S) == CHOOSE x \in S : \A y \in S : x >= y

-----------------------------------------------------------------------------
(***************************************************************************)
(*                         PART  (Scenarios 1, 2, 6, 7, 8)                 *)
(***************************************************************************)
Search == 0                 \* the search's w_id is nworkers - 1 (C:27880); 0 here
Workers == 1..NW
Procs == {Search} \cup Workers

VARIABLES
    c,                      \* the level
    pLo, pHi, partSize,     \* expand_level: the part [pLo, pHi) and `part` (C:27899-27912)
    nextB, bw, done,        \* control->next, batches[b].worker (-1 given back, -2 none) and .done
    results,                \* results[i]: state i's header {clean} and its Founds
    claims,                 \* claims[fp]: key set, owner (state index, NoOwner for 0), st, loc
    mloc,                   \* the loc each claim had as the search merged it (-1: not merged)
    nclaims, claimedCnt, starved,   \* control->nclaims, ->claimed, ->starved
    budget,                 \* w_budget of each process
    pc, bat, idx, k,        \* each process's place: batch, state, successor
    found, wclean, okS,     \* w_found (the Founds), w_clean, settle's ok
    pend, wregs,            \* register effects of the state being expanded; those kept
    si, acc,                \* the state the search merges next; what it has merged
    sp, exitStatus,         \* the search's place in run_level / expand_level / search
    parentStatus,           \* what the parent process ends with
    alive, pipeIn, pipeOut, \* each worker alive; wake byte to it; "x" from it
    rdNext,                 \* the worker the search reads next (C:27886)
    internFrozen,           \* intern_frozen (C:27882, 27891)
    nestedStart,            \* a run_level began while one was in progress
    runs, gen,              \* fingerprints spilled to runs; fp_gen (C:17669)
    fGen, fRuns,            \* fp_gen and the runs the workers were forked with
    partKnown, partTable,   \* the fingerprint set, and its table, as the part began
    jitLoads, jitBuilt, fJit,   \* jit_loads; a build cc finished; jit_loads at fork
    cache                   \* a liveness job's shared array (FPS: tlc_fps)

partVars == <<c, pLo, pHi, partSize, nextB, bw, done, results, claims, mloc,
              nclaims, claimedCnt, starved, budget, pc, bat, idx, k, found,
              wclean, okS, pend, wregs, si, acc, sp, exitStatus, parentStatus,
              alive, pipeIn, pipeOut, rdNext, internFrozen, nestedStart, runs,
              gen, fGen, fRuns, partKnown, partTable, jitLoads, jitBuilt, fJit,
              cache>>
loopVars  == <<pLo, pHi, partSize>>
batchVars == <<nextB, bw, done>>
claimVars == <<claims, mloc, nclaims, claimedCnt, starved, budget>>
procVars  == <<pc, bat, idx, k, found, wclean, okS, pend>>
resVars   == <<results, wregs, cache>>
srchVars  == <<si, acc, sp, exitStatus, parentStatus, rdNext, internFrozen, nestedStart>>
lifeVars  == <<alive, pipeIn, pipeOut>>
fpVars    == <<runs, gen, fGen, fRuns, partKnown, partTable>>
jitVars   == <<jitLoads, jitBuilt, fJit>>

L == Len(c.succ)
NoOwner == L + 1            \* owner 0: rank 0, later than every state (C:27473)
FpsOf(x) == x.known \cup UNION {Range(x.succ[i]) : i \in DOMAIN x.succ}
AllFps == FpsOf(c)
MaxL == Max({Len(x.succ) : x \in Cases})

\* Batch b of the part covers [First(b), EndOf(b)) (C:27932, 27674)
NB == IF pHi > pLo THEN (pHi - pLo + B - 1) \div B ELSE 0
First(b) == pLo + (b - 1) * B
EndOf(b) == IF pLo + b * B < pHi THEN pLo + b * B ELSE pHi
BatchOf(i) == (i - pLo) \div B + 1

\* The successors process p computes for state i, with the code it runs:
\* compiled once the JIT is loaded in its address space (C:22527-22580).
\* JitAgrees = FALSE abstracts D-40: the compiled CHOOSE/filter keeps an
\* element the interpreter skips, so the state has fewer successors.
CodeOf(p) == IF p = Search THEN jitLoads ELSE fJit
SuccAt(i, code) ==
    IF code > 0 /\ ~JitAgrees /\ i \in c.jitDiff /\ c.succ[i] # <<>>
    THEN SubSeq(c.succ[i], 1, Len(c.succ[i]) - 1)
    ELSE c.succ[i]
SuccOf(p, i) == SuccAt(i, CodeOf(p))

\* The representative a state stores: under SYMMETRY/VIEW the expanding
\* state's own; otherwise every maker encodes the same state (C:27473).
Loc(i) == IF Sym THEN i ELSE 0

\* One process expanding state i (next_emit, C:26043; expand_one, C:27193):
\* a successor in the set is seen; a new one is checked (its invariant
\* counted in evals) and added; a bad one is a violation returned as a
\* status; an error state longjmps (C:29357).
AddedFps(a) == {a.added[j][1] : j \in DOMAIN a.added}
KnownIn(a) == c.known \cup AddedFps(a)
RECURSIVE ExpandSeq(_, _, _, _)
ExpandSeq(a, i, s, j) ==
    IF a.status # "ok" \/ j > Len(s) THEN a
    ELSE LET fp == s[j] IN
         IF fp \in KnownIn(a) THEN ExpandSeq(a, i, s, j + 1)
         ELSE IF fp \in c.bad
              THEN [a EXCEPT !.status = "invariant", !.at = i, !.evals = @ + 1]
              ELSE ExpandSeq([a EXCEPT !.added = Append(@, <<fp, i, Loc(i)>>),
                                       !.evals = @ + 1], i, s, j + 1)
StepSeq(a, i, s) ==
    IF a.status # "ok" THEN a
    ELSE IF i \in c.error THEN [a EXCEPT !.status = "error", !.at = i]
    ELSE ExpandSeq(a, i, s, 1)
Start == [added |-> <<>>, status |-> "ok", at |-> 0, evals |-> 0]
RECURSIVE SequentialTo(_)
SequentialTo(i) == IF i = 0 THEN Start ELSE StepSeq(SequentialTo(i - 1), i, c.succ[i])
Sequential == SequentialTo(L)     \* -workers 1, no -jit: the reference

\* The fingerprint set: c.known and what the search added; `runs` holds the
\* spilled ones, the table the rest (C:17389-17403).
FpSet == KnownIn(acc)
TableSet == FpSet \ runs
FpFull == FpCap > 0 /\ (Cardinality(TableSet) + 1) * 2 >= FpCap   \* fp_full C:17692

\* What process p's fp_find (C:17442) finds.  A worker reads the table as
\* the part began (control->fp_table, C:27866, 27747) and the runs it was
\* forked with; the search's inserts during the level it may or may not see
\* (no ordering: D-8, Workers.tla).  The search, stealing, reads its own
\* live set.
MustSee(p) == IF p = Search THEN FpSet ELSE fRuns \cup partTable
MaySee(p)  == IF p = Search THEN {} ELSE FpSet \ partKnown

\* expand_level's part (C:27900-27901) and run_level's table (C:27903-27904).
FirstPart(x) == IF Job = "FPS" THEN Len(x.succ)
                ELSE IF MaxClaims < 4 * Growth * Len(x.succ) THEN MaxClaims \div (4 * Growth)
                ELSE Len(x.succ)
RECURSIVE Pow2From(_, _)
Pow2From(n, want) == IF n < want /\ n < MaxClaims THEN Pow2From(2 * n, want) ELSE n
ClaimsFor(cnt) == Pow2From(MinClaims, 4 * cnt * Growth)
PartEndFrom(at, part, hi) == IF hi - at > part THEN at + part ELSE hi   \* C:27903

EmptyClaim == [key |-> FALSE, own |-> NoOwner, st |-> "claimed", loc |-> 0]
Truth(i) == Len(c.succ[i]) + 1     \* a liveness job's value of item i: never 0

PartInit ==
    /\ c \in (IF Focus = "part" THEN Cases ELSE {CHOOSE x \in Cases : TRUE})
    /\ partSize = FirstPart(c)
    /\ pLo = 1
    /\ pHi = PartEndFrom(1, FirstPart(c), Len(c.succ) + 1)
    /\ nextB = 1
    /\ bw = [b \in 1..MaxL |-> -2]
    /\ done = [b \in 1..MaxL |-> FALSE]
    /\ results = [i \in 1..MaxL |-> [clean |-> FALSE, found |-> <<>>]]
    /\ claims = [fp \in FpsOf(c) |-> [key |-> FALSE, own |-> Len(c.succ) + 1, st |-> "claimed", loc |-> 0]]
    /\ mloc = [fp \in FpsOf(c) |-> -1]
    /\ nclaims = 0 /\ claimedCnt = 0 /\ starved = FALSE
    /\ budget = [p \in Procs |-> 0]
    /\ pc = [p \in Procs |-> IF p = Search THEN "idle" ELSE "sleep"]
    /\ bat = [p \in Procs |-> 0]
    /\ idx = [p \in Procs |-> 0]
    /\ k = [p \in Procs |-> 0]
    /\ found = [p \in Procs |-> <<>>]
    /\ wclean = [p \in Procs |-> TRUE]
    /\ okS = [p \in Procs |-> TRUE]
    /\ pend = [p \in Procs |-> 0]
    /\ wregs = 0
    /\ si = 1
    /\ acc = Start
    /\ sp = "setup"
    /\ exitStatus = "none"
    /\ parentStatus = "running"
    /\ alive = [w \in Workers |-> TRUE]
    /\ pipeIn = [w \in Workers |-> 0]
    /\ pipeOut = [w \in Workers |-> 0]
    /\ rdNext = 1
    /\ internFrozen = FALSE
    /\ nestedStart = FALSE
    /\ runs = {} /\ gen = 0 /\ fGen = 0 /\ fRuns = {}
    /\ partKnown = c.known /\ partTable = c.known
    /\ jitLoads = 0 /\ jitBuilt = FALSE /\ fJit = 0
    /\ cache = [i \in 1..MaxL |-> 0]

\* ---- the search: run_level's setup (C:27852-27876) ----------------------
\* fp_spill when the table is full (C:27855, 17671); jit_expanding(lo), which
\* loads a build cc has finished (C:27856, 21761, 22527); workers forked
\* again if a spill or a load happened since their fork (C:27857-27858,
\* 27792, 27767); then control, the claims and the batches reset
\* (C:27859-27876).  All of it while every worker is blocked on its pipe.
SearchSetup ==
    /\ sp = "setup"
    /\ parentStatus = "running"
    /\ LET spill == Job = "EXPAND" /\ FpFull                          \* C:27855
           runs1 == IF spill THEN runs \cup TableSet ELSE runs        \* C:17671-17688
           gen1  == IF spill THEN gen + 1 ELSE gen                    \* C:17686
       IN \E load \in (IF jitBuilt /\ Job = "EXPAND" THEN {TRUE, FALSE} ELSE {FALSE}):   \* C:27856, 21768-21772
          LET loads1 == IF load THEN jitLoads + 1 ELSE jitLoads       \* C:22578
              refork == gen1 # fGen \/ loads1 # fJit                   \* C:27857
          IN /\ runs' = runs1
             /\ gen' = gen1
             /\ jitLoads' = loads1
             /\ jitBuilt' = (jitBuilt /\ ~load)
             /\ IF refork
                THEN \* stop_workers: close the pipes, waitpid (a dead one is reaped);
                     \* start_workers: fork again, each blocked on its pipe (C:27792-27797, 27767-27790)
                     /\ fGen' = gen1 /\ fJit' = loads1 /\ fRuns' = runs1
                     /\ alive' = [w \in Workers |-> TRUE]
                     /\ pipeIn' = [w \in Workers |-> 0]
                     /\ pipeOut' = [w \in Workers |-> 0]
                     /\ pc' = [p \in Procs |-> IF p = Search THEN "idle" ELSE "sleep"]
                ELSE UNCHANGED <<fGen, fJit, fRuns, alive, pipeIn, pipeOut, pc>>
             /\ partKnown' = FpSet
             /\ partTable' = FpSet \ runs1                             \* control->fp_table C:27866
    /\ nclaims' = ClaimsFor(pHi - pLo)                                 \* C:27903-27904, 27870
    /\ claims' = [fp \in AllFps |-> EmptyClaim]                        \* memset C:27869
    /\ mloc' = [fp \in AllFps |-> -1]
    /\ claimedCnt' = 0 /\ starved' = FALSE                             \* C:27871-27872
    /\ nextB' = 1                                                      \* C:27873
    /\ done' = [b \in 1..MaxL |-> FALSE]                               \* C:27874
    /\ bw' = [b \in 1..MaxL |-> -2]
    /\ si' = pLo
    /\ sp' = "waking"
    /\ UNCHANGED <<c, loopVars, results, budget, bat, idx, k, found, wclean,
                   okS, pend, wregs, acc, exitStatus, parentStatus, rdNext,
                   internFrozen, nestedStart, cache>>

\* Wake: one byte to each worker (C:27878-27879).  A worker that died while
\* idle closed its pipe's read end: write raises SIGPIPE, which nothing
\* ignores here (only C:28094, 28564), and the parent dies with 141 (D-2);
\* the "a worker stopped" branch is unreachable.  The live workers then
\* read EOF and exit.
SearchWake ==
    /\ sp = "waking"
    /\ IF \E w \in Workers : ~alive[w]
       THEN /\ parentStatus' = "sigpipe"
            /\ sp' = "finished"
            /\ alive' = [w \in Workers |-> FALSE]
            /\ pc' = [p \in Procs |-> IF p = Search THEN pc[p] ELSE "exited"]
            /\ UNCHANGED <<pipeIn, internFrozen>>
       ELSE /\ pipeIn' = [w \in Workers |-> 1]
            /\ internFrozen' = TRUE                                    \* C:27882
            /\ sp' = "merging"
            /\ UNCHANGED <<parentStatus, alive, pc>>
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wclean, okS, pend, wregs, si, acc, exitStatus,
                   pipeOut, rdNext, nestedStart, fpVars, jitVars, cache>>

\* ---- each process: worker_main and expand_batch ------------------------
\* A worker blocked in read() gets the byte (C:27745-27751): w_n = w_budget = 0.
WorkerWake(w) ==
    /\ alive[w] /\ pc[w] = "sleep" /\ pipeIn[w] = 1
    /\ pipeIn' = [pipeIn EXCEPT ![w] = 0]
    /\ pc' = [pc EXCEPT ![w] = "take"]
    /\ budget' = [budget EXCEPT ![w] = 0]                              \* C:27750
    /\ UNCHANGED <<c, loopVars, batchVars, results, claims, mloc, nclaims,
                   claimedCnt, starved, bat, idx, k, found, wclean, okS,
                   pend, wregs, srchVars, alive, pipeOut, fpVars, jitVars, cache>>

\* The search takes a batch only while it waits for the one it merges next
\* (C:27927-27928, 27983 steal_batch).
SearchMayTake ==
    /\ sp = "merging" /\ pc[Search] = "idle"
    /\ si < pHi /\ ~done[BatchOf(si)]

CanTake(p) == IF p = Search THEN SearchMayTake ELSE alive[p] /\ pc[p] = "take"

\* expand_batch (C:27660-27683): b = fetch_add(next); record worker and
\* expand its states.
Take(p) ==
    /\ CanTake(p)
    /\ nextB <= NB
    /\ nextB' = nextB + 1
    /\ bw' = [bw EXCEPT ![nextB] = p]                                   \* C:27669
    /\ pc' = [pc EXCEPT ![p] = "state"]
    /\ bat' = [bat EXCEPT ![p] = nextB]
    /\ idx' = [idx EXCEPT ![p] = First(nextB)]
    /\ UNCHANGED <<c, loopVars, done, results, claimVars, k, found, wclean,
                   okS, pend, wregs, srchVars, lifeVars, fpVars, jitVars, cache>>

\* Its results are full (w_n > results_room()): the batch is given back,
\* worker = -1, done = 1, and expand_batch returns 0 (C:27663-27666).  A
\* worker then takes no more this part; the search spins and may give back
\* the next one too (N1).  A liveness job writes no results: never.
TakeGiveBack(p) ==
    /\ CanTake(p)
    /\ Job = "EXPAND"
    /\ nextB <= NB
    /\ nextB' = nextB + 1
    /\ bw' = [bw EXCEPT ![nextB] = -1]
    /\ done' = [done EXCEPT ![nextB] = TRUE]
    /\ pc' = IF p = Search THEN pc ELSE [pc EXCEPT ![p] = "tally"]
    /\ UNCHANGED <<c, loopVars, results, claimVars, bat, idx, k, found, wclean,
                   okS, pend, wregs, srchVars, lifeVars, fpVars, jitVars, cache>>

\* fetch_add past the last batch: a worker's loop ends (C:27662, 27752).
WorkerNoBatch(w) ==
    /\ alive[w] /\ pc[w] = "take" /\ nextB > NB
    /\ pc' = [pc EXCEPT ![w] = "tally"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wclean, okS, pend, wregs, srchVars, lifeVars, fpVars,
                   jitVars, cache>>

\* tallies_out, then "x" to the search (C:27753-27755), then read() again.
WorkerTally(w) ==
    /\ alive[w] /\ pc[w] = "tally"
    /\ pipeOut' = [pipeOut EXCEPT ![w] = 1]
    /\ pc' = [pc EXCEPT ![w] = "sleep"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wclean, okS, pend, wregs, srchVars, alive, pipeIn,
                   fpVars, jitVars, cache>>

\* The next state of the batch, or its end: done = 1 (C:27682).  A state
\* starts worker_expand (C:27574-27605).  A liveness job (worker_fps)
\* fills its item in the shared array instead.
NextState(p) ==
    /\ IF p = Search THEN TRUE ELSE alive[p]
    /\ pc[p] = "state"
    /\ IF idx[p] >= EndOf(bat[p])
       THEN /\ done' = [done EXCEPT ![bat[p]] = TRUE]                  \* C:27682
            /\ pc' = [pc EXCEPT ![p] = IF p = Search THEN "idle" ELSE "take"]
            /\ UNCHANGED <<results, idx, k, found, wclean, pend, wregs, cache>>
       ELSE IF Job = "FPS"
       THEN /\ cache' = [cache EXCEPT ![idx[p]] = Truth(idx[p])]
            /\ idx' = [idx EXCEPT ![p] = @ + 1]
            /\ UNCHANGED <<done, pc, results, k, found, wclean, pend, wregs>>
       ELSE /\ pc' = [pc EXCEPT ![p] = "succ"]
            /\ k' = [k EXCEPT ![p] = 1]
            /\ found' = [found EXCEPT ![p] = <<>>]
            /\ wclean' = [wclean EXCEPT ![p] = TRUE]                   \* C:27578
            /\ pend' = [pend EXCEPT ![p] = 0]
            /\ UNCHANGED <<done, results, idx, wregs, cache>>
    /\ UNCHANGED <<c, loopVars, nextB, bw, claimVars, bat, okS, srchVars,
                   lifeVars, fpVars, jitVars>>

\* The state's header written: its Founds kept if clean, else dropped, and
\* the register effects of its expansion kept or undone with it
\* (registers_kept(w_clean), C:27610-27618).
Finish(p, cl) ==
    /\ results' = [results EXCEPT ![idx[p]] = [clean |-> cl, found |-> IF cl THEN found[p] ELSE <<>>]]
    /\ wregs' = IF cl THEN wregs + pend[p] ELSE wregs
    /\ pend' = [pend EXCEPT ![p] = 0]
    /\ idx' = [idx EXCEPT ![p] = @ + 1]
    /\ pc' = [pc EXCEPT ![p] = "state"]

Running(p) == IF p = Search THEN TRUE ELSE alive[p]
CurFp(p) == SuccOf(p, idx[p])[k[p]]

\* The successors are all emitted: the state ends (C:27604-27618).  An
\* error state never gets here.
SuccessorEnd(p) ==
    /\ Running(p) /\ pc[p] = "succ"
    /\ k[p] > Len(SuccOf(p, idx[p]))
    /\ idx[p] \notin c.error
    /\ Finish(p, wclean[p])
    /\ UNCHANGED <<c, loopVars, batchVars, claimVars, bat, k, found, wclean,
                   okS, srchVars, lifeVars, fpVars, jitVars, cache>>

\* worker_emit (C:27536-27571): fp_find finds the successor: a Found that
\* names a state (C:27548).
SuccessorSeen(p) ==
    /\ Running(p) /\ pc[p] = "succ"
    /\ k[p] <= Len(SuccOf(p, idx[p]))
    /\ CurFp(p) \in MustSee(p) \cup MaySee(p)
    /\ found' = [found EXCEPT ![p] = Append(@, [fp |-> CurFp(p), kind |-> "seen"])]
    /\ k' = [k EXCEPT ![p] = @ + 1]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, pc, bat, idx,
                   wclean, okS, pend, wregs, srchVars, lifeVars, fpVars,
                   jitVars, cache>>

\* A claim of the budget taken (C:27459-27464): refilled CLAIM_CHUNK at a
\* time from `claimed` when spent.
Spend(p) ==
    \/ /\ budget[p] > 0
       /\ budget' = [budget EXCEPT ![p] = @ - 1]
       /\ UNCHANGED claimedCnt
    \/ /\ budget[p] = 0
       /\ claimedCnt + Chunk <= nclaims \div 2
       /\ claimedCnt' = claimedCnt + Chunk
       /\ budget' = [budget EXCEPT ![p] = Chunk - 1]

\* claim (C:27453-27469): an existing key is returned, not made; a free one
\* takes a claim of the budget and is set by CAS (made).  A claim whose CAS
\* loses to another process setting the same key has taken its budget too
\* and returns that key's claim, not made (C:27466).  Then own() if made or
\* under SYMMETRY/VIEW (C:27560), else the Found names the claim (C:27564).
SuccessorClaim(p) ==
    /\ Running(p) /\ pc[p] = "succ"
    /\ k[p] <= Len(SuccOf(p, idx[p]))
    /\ CurFp(p) \notin MustSee(p)
    /\ LET fp == CurFp(p) IN
       IF claims[fp].key
       THEN /\ IF Sym
               THEN /\ pc' = [pc EXCEPT ![p] = "own"]
                    /\ UNCHANGED <<found, k>>
               ELSE /\ found' = [found EXCEPT ![p] = Append(@, [fp |-> fp, kind |-> "new"])]
                    /\ k' = [k EXCEPT ![p] = @ + 1]
                    /\ UNCHANGED pc
            /\ UNCHANGED claims
            /\ UNCHANGED <<claimedCnt, budget>> \/ Spend(p)
       ELSE /\ Spend(p)
            /\ claims' = [claims EXCEPT ![fp].key = TRUE]
            /\ pc' = [pc EXCEPT ![p] = "own"]
            /\ UNCHANGED <<found, k>>
    /\ UNCHANGED <<c, loopVars, batchVars, results, mloc, nclaims, starved,
                   bat, idx, wclean, okS, pend, wregs, srchVars, lifeVars,
                   fpVars, jitVars, cache>>

\* claim() finds `claimed` past half the table: NULL; starved = 1, the
\* state not clean, the emit stops (C:27461, 27553).  fetch_add has
\* counted the chunk anyway.  The key may have been set since claim() read
\* it free.
SuccessorStarved(p) ==
    /\ Running(p) /\ pc[p] = "succ"
    /\ k[p] <= Len(SuccOf(p, idx[p]))
    /\ CurFp(p) \notin MustSee(p)
    /\ budget[p] = 0
    /\ claimedCnt + Chunk > nclaims \div 2
    /\ claimedCnt' = claimedCnt + Chunk
    /\ starved' = TRUE
    /\ Finish(p, FALSE)
    /\ UNCHANGED <<c, loopVars, batchVars, claims, mloc, nclaims, budget, bat,
                   k, found, wclean, okS, srchVars, lifeVars, fpVars, jitVars, cache>>

\* The state's evaluation fails, after any of its successors: its handler
\* catches the longjmp, the state is not clean and its Founds and register
\* effects are dropped (C:27588-27589, 27610-27618).  Claims it made stay.
StateError(p) ==
    /\ Running(p) /\ pc[p] = "succ"
    /\ idx[p] \in c.error
    /\ Finish(p, FALSE)
    /\ UNCHANGED <<c, loopVars, batchVars, claimVars, bat, k, found, wclean,
                   okS, srchVars, lifeVars, fpVars, jitVars, cache>>

\* An emit that returns 1 with w_clean = 0 for any other reason: an
\* unassigned variable, fp 0, an action property, an outside-model state
\* the search must report, no room in the results (C:27543-27569), or
\* worker_cannot (Print, TLCSet "exit", a string it cannot intern); or at
\* the state's end, a deadlock or no room for its printed text
\* (C:27605, 27609).
GiveUp(p) ==
    /\ Running(p) /\ pc[p] = "succ"
    /\ k[p] <= Len(SuccOf(p, idx[p])) + 1
    /\ Finish(p, FALSE)
    /\ UNCHANGED <<c, loopVars, batchVars, claimVars, bat, k, found, wclean,
                   okS, srchVars, lifeVars, fpVars, jitVars, cache>>

\* own (C:27509-27517): return if the owner is this state or an earlier one
\* (rank >= mine); spin while it is WRITING; else CAS it to me|CLAIMED and
\* settle.  Ranks only rise, so the CAS retry loop is one step here.
OwnReturn(p) ==
    /\ Running(p) /\ pc[p] = "own"
    /\ claims[CurFp(p)].own <= idx[p]                                  \* C:27512
    /\ found' = [found EXCEPT ![p] = Append(@, [fp |-> CurFp(p), kind |-> "new"])]
    /\ k' = [k EXCEPT ![p] = @ + 1]
    /\ pc' = [pc EXCEPT ![p] = "succ"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx,
                   wclean, okS, pend, wregs, srchVars, lifeVars, fpVars,
                   jitVars, cache>>

OwnTake(p) ==
    /\ Running(p) /\ pc[p] = "own"
    /\ LET fp == CurFp(p) IN
       /\ claims[fp].own > idx[p]
       /\ claims[fp].st # "writing"                                    \* C:27513 spins
       /\ claims' = [claims EXCEPT ![fp].own = idx[p], ![fp].st = "claimed"]   \* CAS C:27514
    /\ pc' = [pc EXCEPT ![p] = "settle"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, mloc, nclaims, claimedCnt,
                   starved, budget, bat, idx, k, found, wclean, okS, pend,
                   wregs, srchVars, lifeVars, fpVars, jitVars, cache>>

\* settle, its first part (C:27477-27495): the invariants checked on the
\* successor under its own handler, with settling = 1; ok unless one is
\* violated (or the workers' store half is full).  Not ok makes the state
\* expanding it unclean (C:27496).  TLCSet in the invariant counts.
SettleCheck(p) ==
    /\ Running(p) /\ pc[p] = "settle"
    /\ LET ok == CurFp(p) \notin c.bad IN
       /\ okS' = [okS EXCEPT ![p] = ok]
       /\ wclean' = [wclean EXCEPT ![p] = @ /\ ok]
    /\ pend' = IF InvSetsReg THEN [pend EXCEPT ![p] = @ + 1] ELSE pend
    /\ pc' = [pc EXCEPT ![p] = "writing"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wregs, srchVars, lifeVars, fpVars, jitVars, cache>>

\* settle: CAS me|CLAIMED -> me|WRITING (C:27497-27498).  It fails when an
\* earlier state took the claim over meanwhile: return without writing.
SettleWriting(p) ==
    /\ Running(p) /\ pc[p] = "writing"
    /\ LET fp == CurFp(p) IN
       IF claims[fp].own = idx[p] /\ claims[fp].st = "claimed"
       THEN /\ claims' = [claims EXCEPT ![fp].st = "writing"]
            /\ pc' = [pc EXCEPT ![p] = "publish"]
            /\ UNCHANGED <<found, k>>
       ELSE /\ found' = [found EXCEPT ![p] = Append(@, [fp |-> fp, kind |-> "new"])]
            /\ k' = [k EXCEPT ![p] = @ + 1]
            /\ pc' = [pc EXCEPT ![p] = "succ"]
            /\ UNCHANGED claims
    /\ UNCHANGED <<c, loopVars, batchVars, results, mloc, nclaims, claimedCnt,
                   starved, budget, bat, idx, wclean, okS, pend, wregs,
                   srchVars, lifeVars, fpVars, jitVars, cache>>

\* settle: the encoding copied and loc set if ok, then SETTLED or FAILED
\* stored (C:27499-27504); the Found names the claim (C:27564).
SettlePublish(p) ==
    /\ Running(p) /\ pc[p] = "publish"
    /\ LET fp == CurFp(p) IN
       /\ claims' = [claims EXCEPT ![fp].st = IF okS[p] THEN "settled" ELSE "failed",
                                   ![fp].loc = IF okS[p] THEN Loc(idx[p]) ELSE @]
       /\ found' = [found EXCEPT ![p] = Append(@, [fp |-> fp, kind |-> "new"])]
    /\ k' = [k EXCEPT ![p] = @ + 1]
    /\ pc' = [pc EXCEPT ![p] = "succ"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, mloc, nclaims, claimedCnt,
                   starved, budget, bat, idx, wclean, okS, pend, wregs,
                   srchVars, lifeVars, fpVars, jitVars, cache>>

\* A worker dies anywhere: OOM kill, SIGSEGV/SIGBUS, or stop() in a worker,
\* which is exit() since quit = NULL (C:171-174, 27742).  Its batch is never
\* done; its claims stay CLAIMED or WRITING; its pipes close.
WorkerCrash(w) ==
    /\ alive[w]
    /\ parentStatus = "running"
    /\ alive' = [alive EXCEPT ![w] = FALSE]
    /\ pc' = [pc EXCEPT ![w] = "dead"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wclean, okS, pend, wregs, srchVars, pipeIn, pipeOut,
                   fpVars, jitVars, cache>>

\* ---- the search merges (merge_level C:27925-27957, merge_atoms C:27981) --
NewFps(i) == {results[i].found[j].fp : j \in {j \in DOMAIN results[i].found : results[i].found[j].kind = "new"}}
Header(i) == bw[BatchOf(i)] # -1 /\ results[i].clean               \* C:27932, 27940
Pending(i) == \E fp \in NewFps(i) : claims[fp].st \in {"claimed", "writing"}   \* mergeable spins C:27806
Settled(i) == \A fp \in NewFps(i) : claims[fp].st = "settled"          \* C:27807

\* merge_found (C:27814-27837): each new Found is the claim's state, added
\* from c->loc unless merged already or in the live set (fp_find).
RECURSIVE MergeFound(_, _, _, _)
MergeFound(a, fs, i, j) ==
    IF j > Len(fs) THEN a
    ELSE LET fp == fs[j].fp IN
         IF fs[j].kind = "seen" \/ fp \in KnownIn(a) THEN MergeFound(a, fs, i, j + 1)
         ELSE MergeFound([a EXCEPT !.added = Append(@, <<fp, i, claims[fp].loc>>)], fs, i, j + 1)

MergeState ==
    /\ Job = "EXPAND"
    /\ sp = "merging" /\ pc[Search] = "idle"
    /\ si < pHi /\ done[BatchOf(si)]                                   \* C:27927
    /\ Header(si) /\ ~Pending(si) /\ Settled(si)                       \* C:27940
    /\ acc' = MergeFound(acc, results[si].found, si, 1)                \* C:27946
    /\ mloc' = [fp \in AllFps |-> IF fp \in NewFps(si) /\ mloc[fp] = -1 THEN claims[fp].loc ELSE mloc[fp]]
    /\ si' = si + 1
    /\ UNCHANGED <<c, loopVars, batchVars, results, claims, nclaims, claimedCnt,
                   starved, budget, procVars, wregs, sp, exitStatus,
                   parentStatus, rdNext, internFrozen, nestedStart, lifeVars,
                   fpVars, jitVars, cache>>

\* given_back++, expand_state(idx) (C:27950-27952): one process's
\* expansion, with the code the search runs, which expand_one may load
\* first (C:27194, 21761).  A violation returns a status (C:27952); an
\* evaluation error longjmps to search()'s handler (C:29357), past
\* run_level's stop and reads (C:27884-27891): D-4.
ReExpand ==
    /\ Job = "EXPAND"
    /\ sp = "merging" /\ pc[Search] = "idle"
    /\ si < pHi /\ done[BatchOf(si)]
    /\ ~Header(si) \/ (~Pending(si) /\ ~Settled(si))
    /\ \E load \in (IF jitBuilt THEN {TRUE, FALSE} ELSE {FALSE}):
       LET loads1 == IF load THEN jitLoads + 1 ELSE jitLoads
           a1 == StepSeq(acc, si, SuccAt(si, loads1))
       IN /\ jitLoads' = loads1
          /\ jitBuilt' = (jitBuilt /\ ~load)
          /\ acc' = a1
          /\ sp' = CASE a1.status = "ok"        -> "merging"
                     [] a1.status = "invariant" -> "stopping"
                     [] OTHER                   -> "unwound"
    /\ si' = si + 1
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, procVars, wregs,
                   exitStatus, parentStatus, rdNext, internFrozen, nestedStart,
                   lifeVars, fpVars, fJit, cache>>

\* merge_atoms: each batch done, in order (C:27982-27985).
MergeAtom ==
    /\ Job = "FPS"
    /\ sp = "merging" /\ pc[Search] = "idle"
    /\ si < pHi /\ done[BatchOf(si)]
    /\ si' = EndOf(BatchOf(si))
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, procVars, wregs,
                   acc, sp, exitStatus, parentStatus, rdNext, internFrozen,
                   nestedStart, lifeVars, fpVars, jitVars, cache>>

MergeEnd ==
    /\ sp = "merging" /\ pc[Search] = "idle"
    /\ si >= pHi
    /\ sp' = "stopping"
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, procVars, wregs,
                   si, acc, exitStatus, parentStatus, rdNext, internFrozen,
                   nestedStart, lifeVars, fpVars, jitVars, cache>>

\* After the merge returns, next = nbatches: the workers take no more (C:27884).
SearchStop ==
    /\ sp = "stopping"
    /\ nextB' = Max({nextB, NB + 1})
    /\ sp' = "reading"
    /\ rdNext' = 1
    /\ UNCHANGED <<c, loopVars, bw, done, results, claimVars, procVars, wregs,
                   si, acc, exitStatus, parentStatus, internFrozen, nestedStart,
                   lifeVars, fpVars, jitVars, cache>>

\* read one byte from each worker in turn (C:27885-27889): EOF from a dead
\* one prints "a worker stopped" and stop(MANYAN_ERROR), which longjmps to
\* manyan_check: SIGKILL to every worker, then exit 255 (C:44640-44644).
SearchRead ==
    /\ sp = "reading" /\ rdNext <= NW
    /\ \/ /\ pipeOut[rdNext] = 1
          /\ pipeOut' = [pipeOut EXCEPT ![rdNext] = 0]
          /\ rdNext' = rdNext + 1
          /\ UNCHANGED <<sp, parentStatus, alive, pc>>
       \/ /\ pipeOut[rdNext] = 0 /\ ~alive[rdNext]
          /\ parentStatus' = "workerstopped"
          /\ sp' = "finished"
          /\ alive' = [w \in Workers |-> FALSE]
          /\ pc' = [p \in Procs |-> IF p = Search THEN pc[p] ELSE "exited"]
          /\ UNCHANGED <<pipeOut, rdNext>>
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wclean, okS, pend, wregs, si, acc, exitStatus,
                   internFrozen, nestedStart, pipeIn, fpVars, jitVars, cache>>

\* run_level's end (C:27890-27892), then expand_level (C:27907-27909): a
\* status ends the search; else the part halves after it starved, and the
\* next part begins at its end.  Past the level, the check ends.
PartEnd ==
    /\ sp = "reading" /\ rdNext > NW
    /\ internFrozen' = FALSE                                           \* C:27891
    /\ IF Job = "FPS" \/ acc.status # "ok" \/ pHi > L
       THEN /\ sp' = "exiting"
            /\ exitStatus' = IF acc.status = "ok" THEN "ok" ELSE "violation"
            /\ UNCHANGED loopVars
       ELSE LET part1 == IF starved /\ partSize > B * (NW + 1)          \* C:27908
                         THEN partSize \div 2 ELSE partSize
            IN /\ partSize' = part1
               /\ pLo' = pHi                                           \* C:27909
               /\ pHi' = PartEndFrom(pHi, part1, L + 1)                \* C:27903
               /\ sp' = "setup"
               /\ UNCHANGED exitStatus
    /\ UNCHANGED <<c, batchVars, results, claimVars, procVars, wregs, si, acc,
                   parentStatus, rdNext, nestedStart, lifeVars, fpVars,
                   jitVars, cache>>

\* search()'s handler after the longjmp (C:29357-29540): live_fails(1) may
\* start the EVALS job, which falls back to one process while intern_frozen
\* is set (C:34834); the check returns the evaluation error.
SearchHandler ==
    /\ sp = "unwound"
    /\ LET starts == ~internFrozen      \* run_level only if intern_frozen is clear (C:34834)
       IN nestedStart' = (nestedStart \/ (starts /\ internFrozen))
    /\ exitStatus' = "evalerror"
    /\ sp' = "exiting"
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, procVars, wregs,
                   si, acc, parentStatus, rdNext, internFrozen, lifeVars,
                   fpVars, jitVars, cache>>

\* check_model returns: stop_workers closes the pipes and waits for each
\* worker (C:44216, 27792-27797).  A worker still taking batches after the
\* longjmp finishes them first; a blocked one sees EOF and exits.
SearchExit ==
    /\ sp = "exiting"
    /\ \A w \in Workers : ~alive[w] \/ pc[w] = "sleep"
    /\ parentStatus' = exitStatus
    /\ sp' = "finished"
    /\ alive' = [w \in Workers |-> FALSE]
    /\ pc' = [p \in Procs |-> IF p = Search THEN pc[p] ELSE "exited"]
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, bat, idx, k,
                   found, wclean, okS, pend, wregs, si, acc, exitStatus, rdNext,
                   internFrozen, nestedStart, pipeIn, pipeOut, fpVars, jitVars, cache>>

\* The JIT's forked cc finishes a build (C:22487-22495); the parent loads it
\* at its next jit_expanding (C:21768-21772).
CcFinish ==
    /\ Job = "EXPAND"
    /\ parentStatus = "running"
    /\ ~jitBuilt
    /\ jitBuilt' = TRUE
    /\ UNCHANGED <<c, loopVars, batchVars, results, claimVars, procVars, wregs,
                   srchVars, lifeVars, fpVars, jitLoads, fJit, cache>>

ProcStep(p) ==
    \/ Take(p) \/ NextState(p) \/ SuccessorEnd(p) \/ SuccessorSeen(p)
    \/ SuccessorClaim(p) \/ SuccessorStarved(p) \/ OwnReturn(p) \/ OwnTake(p)
    \/ SettleCheck(p) \/ SettleWriting(p) \/ SettlePublish(p) \/ StateError(p)
WorkerStep(w) == ProcStep(w) \/ WorkerWake(w) \/ WorkerNoBatch(w) \/ WorkerTally(w)
SearchStep ==
    \/ ProcStep(Search)
    \/ SearchSetup \/ SearchWake \/ MergeState \/ ReExpand \/ MergeAtom
    \/ MergeEnd \/ SearchStop \/ SearchRead \/ PartEnd \/ SearchHandler
    \/ SearchExit

PartNext ==
    \/ SearchStep
    \/ \E w \in Workers : WorkerStep(w)
    \/ \E p \in Procs : TakeGiveBack(p) \/ GiveUp(p)
    \/ \E w \in Workers : WorkerCrash(w)
    \/ CcFinish

-----------------------------------------------------------------------------
\* Part invariants

PartTypeOK ==
    /\ sp \in {"setup", "waking", "merging", "stopping", "reading", "unwound", "exiting", "finished"}
    /\ parentStatus \in {"running", "ok", "violation", "evalerror", "workerstopped", "sigpipe"}
    /\ \A p \in Procs : pc[p] \in {"idle", "sleep", "take", "state", "succ", "own", "settle",
                                  "writing", "publish", "tally", "dead", "exited"}
    /\ \A fp \in AllFps : claims[fp].st \in {"claimed", "settled", "failed", "writing"}
    /\ pLo \in 1..(MaxL + 1) /\ pHi \in 1..(MaxL + 1)
    /\ nextB \in Nat

\* The level, once the search is done with it, is the one -workers 1 finds:
\* the states added, their parents, their representatives, their order, and
\* the first error, with the matching exit status (docs/manual.md Workers).
StatusOf(a) == CASE a.status = "ok" -> "ok" [] a.status = "invariant" -> "violation" [] OTHER -> "evalerror"
Same ==
    (Job = "EXPAND" /\ parentStatus \in {"ok", "violation", "evalerror"}) =>
        /\ acc.added = Sequential.added
        /\ acc.status = Sequential.status
        /\ acc.at = Sequential.at
        /\ parentStatus = StatusOf(Sequential)

\* A fingerprint in the set as the part began is never claimed (Workers.tla).
OneClaim == \A fp \in AllFps : claims[fp].key => fp \notin partKnown

\* Under SYMMETRY/VIEW each state added keeps the representative the earliest
\* state reaching it made: its parent's (93eb3045 regression).
EarliestOwner == Sym => \A j \in DOMAIN acc.added : acc.added[j][3] = acc.added[j][2]

\* A claim merged keeps the loc the search read (C:27822-27828).
LocStableAtMerge == \A fp \in AllFps : mloc[fp] # -1 => (claims[fp].st = "settled" /\ claims[fp].loc = mloc[fp])

\* Each invariant evaluation's register effects count once: as many as the
\* states one process adds (docs/manual.md: "each expansion counts once"). D-7.
NoUndoneEffectsLost ==
    (InvSetsReg /\ Job = "EXPAND" /\ parentStatus = "ok") => wregs + acc.evals = Sequential.evals

\* Every part of the loop covers a state at least (D-3).
PartProgress == (Job = "EXPAND" /\ sp \in {"setup", "waking", "merging"} /\ pLo <= L) => pHi > pLo

\* Once the search has left the merge, no batch is left to take (D-4).
StopReleasesWorkers == sp \in {"reading", "unwound", "exiting"} => nextB > NB

\* run_level never begins while another is in progress (4096e39c, 38a01ea7).
NoNestedRunLevel == ~nestedStart

\* A woken worker finds every fingerprint in the set as its part began:
\* none spilled out of its sight (Scenario 6).
FpSetExact ==
    /\ runs \subseteq FpSet
    /\ \A w \in Workers : (alive[w] /\ pc[w] \notin {"sleep", "dead", "exited"}) =>
            partKnown \subseteq (fRuns \cup partTable)

\* A liveness job's values are each item's (Scenario 8).
VerdictSame == (Job = "FPS" /\ parentStatus = "ok") => \A i \in 1..L : cache[i] = Truth(i)

\* Liveness: the level part ends (D-3, D-4); the parent ends with a
\* documented status, never hung or killed by SIGPIPE (D-1, D-2).
PartTerminates == <>(sp = "finished")
EndsOrFailsLoudly == <>(parentStatus \in {"ok", "violation", "evalerror", "workerstopped"})

-----------------------------------------------------------------------------
(***************************************************************************)
(*                         DIST  (Scenario 3)                              *)
(***************************************************************************)
DWorkers == 1..NJ
DSlots == 1..NJ             \* peers[]: a slot per connection, reused (C:28189-28192)
DHeld == 2                  \* DIST_HELD (C:28070)
NL == Len(DLevels)
DNB(l) == Len(DLevels[l])
DMaxNB == Max({DNB(l) : l \in 1..NL} \cup {1})

VARIABLES
    dph,            \* the coordinator: wait, level, loop, poll, merge, after, done, killed
    lv, cb,         \* the level and the batch dist_level merges next
    dser,           \* dist_serial
    bpeer,          \* dist_batches[b].peer: -1 unsent, a slot, -2 done
    bres, bfrom,    \* a DONE's result kept, and <<serial, worker>> it came from
    sentTo,         \* <<serial, worker>> each batch was last sent to
    sfd,            \* each slot's connection: the worker, or 0 for fd -1
    sready, held, fpsSent,  \* peers[i].ready, .held, .fps
    wst,            \* each joined worker process: off, conn, loading, serving, silent, gone
    c2w, w2c,       \* each connection's bytes in flight, by frame
    known,          \* each worker's dist_known
    dsearch,        \* the coordinator's search: [seen, order, acc]
    mlog,           \* the batches merged or expanded, in order: <<level, batch>>
    dck,            \* the last checkpoint written (C:28343), or NoDck
    dkills          \* coordinator kills so far (bookkeeping for MC)

distVars == <<dph, lv, cb, dser, bpeer, bres, bfrom, sentTo, sfd, sready, held,
              fpsSent, wst, c2w, w2c, known, dsearch, mlog, dck, dkills>>
coordVars == <<dph, lv, cb, dser, bpeer, bres, bfrom, sentTo, sfd, sready,
               held, fpsSent, dsearch, mlog, dck, dkills>>

RECURSIVE SetToSeq(_)
SetToSeq(S) == IF S = {} THEN <<>> ELSE LET x == Min(S) IN <<x>> \o SetToSeq(S \ {x})

\* A state's successors added as one process adds them: those not seen,
\* each once, in order (next_emit; dist_merge's fp_find, C:28293).
RECURSIVE AddFps(_, _, _, _)
AddFps(a, s, j, tag) ==
    IF j > Len(s) THEN a
    ELSE IF s[j] \in a.seen THEN AddFps(a, s, j + 1, tag)
    ELSE AddFps([a EXCEPT !.seen = @ \cup {s[j]}, !.order = Append(@, s[j]),
                          !.acc = Append(@, <<s[j]>> \o tag)], s, j + 1, tag)
RECURSIVE AddStates(_, _, _, _)
AddStates(a, sts, i, tag) == IF i > Len(sts) THEN a ELSE AddStates(AddFps(a, sts[i], 1, tag), sts, i + 1, tag)
RECURSIVE AddBatches(_, _, _)
AddBatches(a, l, b) == IF b > DNB(l) THEN a ELSE AddBatches(AddStates(a, DLevels[l][b], 1, <<l, b>>), l, b + 1)
RECURSIVE AddLevels(_, _)
AddLevels(a, l) == IF l > NL THEN a ELSE AddLevels(AddBatches(a, l, 1), l + 1)
DStart == [seen |-> DInit, order |-> SetToSeq(DInit), acc |-> <<>>]
NoDck == [lv |-> 0, cb |-> 0, dsearch |-> DStart, mlog |-> <<>>]
DSequential == AddLevels(DStart, 1)     \* the one-process run

\* The batches of the levels sent to workers, in order.
RECURSIVE InOrderFrom(_)
InOrderFrom(l) == IF l > NL THEN <<>>
                  ELSE (IF l \in DSmall THEN <<>> ELSE [b \in 1..DNB(l) |-> <<l, b>>]) \o InOrderFrom(l + 1)
InOrder == InOrderFrom(1)

Msg(t) == [t |-> t, ser |-> 0, b |-> 0, fps |-> {}, sts |-> <<>>, res |-> <<>>, from |-> 0]
InSlot(j) == \E i \in DSlots : sfd[i] = j
Connected(j) == wst[j] \in {"conn", "loading", "serving", "silent"}

DistInit ==
    /\ dph = "wait"
    /\ lv = 1 /\ cb = 1 /\ dser = 0
    /\ bpeer = [b \in 1..DMaxNB |-> -2]
    /\ bres = [b \in 1..DMaxNB |-> <<>>]
    /\ bfrom = [b \in 1..DMaxNB |-> <<0, 0>>]
    /\ sentTo = [b \in 1..DMaxNB |-> <<0, 0>>]
    /\ sfd = [i \in DSlots |-> 0]
    /\ sready = [i \in DSlots |-> FALSE]
    /\ held = [i \in DSlots |-> 0]
    /\ fpsSent = [i \in DSlots |-> 0]
    /\ wst = [j \in DWorkers |-> "off"]
    /\ c2w = [j \in DWorkers |-> <<>>]
    /\ w2c = [j \in DWorkers |-> <<>>]
    /\ known = [j \in DWorkers |-> {}]
    /\ dsearch = DStart
    /\ mlog = <<>>
    /\ dck = NoDck
    /\ dkills = 0

\* ---- the coordinator ----------------------------------------------------
\* dist_wait (C:28221-28226) returns once a worker is ready.
DistWaitDone ==
    /\ dph = "wait"
    /\ \E i \in DSlots : sready[i]
    /\ dph' = "level"
    /\ UNCHANGED <<lv, cb, dser, bpeer, bres, bfrom, sentTo, sfd, sready, held,
                   fpsSent, wst, c2w, w2c, known, dsearch, mlog, dck, dkills>>

\* search()'s loop (C:29589-29610): a level under dist_level_min is
\* expanded alone, with no dist_poll; another goes to dist_level, which
\* numbers it (dist_serial++) and marks its batches unsent (C:28309-28316).
\* After a recovery the level resumes at batch cb.  Past the last level,
\* dist_stop closes every connection (C:44217, 28139-28146): each worker
\* reads EOF and exits 0 (D-19); one never accepted gets a reset.
DistLevel ==
    /\ dph = "level"
    /\ IF lv > NL
       THEN /\ dph' = "done"
            /\ sfd' = [i \in DSlots |-> 0]
            /\ sready' = [i \in DSlots |-> FALSE]
            /\ wst' = [j \in DWorkers |-> IF wst[j] = "off" THEN "off" ELSE "gone"]
            /\ UNCHANGED <<lv, cb, dser, bpeer, dsearch, mlog>>
       ELSE IF lv \in DSmall
       THEN /\ dsearch' = AddBatches(dsearch, lv, cb)
            /\ lv' = lv + 1 /\ cb' = 1
            /\ UNCHANGED <<dph, dser, bpeer, sfd, sready, wst, mlog>>
       ELSE /\ dser' = dser + 1                                         \* C:28310
            /\ bpeer' = [b \in 1..DMaxNB |-> IF b >= cb /\ b <= DNB(lv) THEN -1 ELSE -2]   \* C:28316
            /\ dph' = "loop"
            /\ UNCHANGED <<lv, cb, sfd, sready, wst, dsearch, mlog>>
    /\ bfrom' = [b \in 1..DMaxNB |-> <<0, 0>>]     \* history: no DONE kept yet this level
    /\ UNCHANGED <<bres, sentTo, held, fpsSent, c2w, w2c, known, dck, dkills>>

\* dist_level's inner loop (C:28321-28333): every ready peer with room is
\* sent the lowest unsent batch from b on (dist_send C:28228-28251, with
\* the fingerprints of the states found since its last); then the batch b
\* is done, or unsent with no peer ready (expand it alone), or poll.
FirstUnsent(bp) == LET S == {x \in cb..DNB(lv) : bp[x] = -1} IN IF S = {} THEN 0 ELSE Min(S)
SendOne(st, i) ==
    IF ~sready[i] \/ st.held[i] >= DHeld THEN st
    ELSE LET x == FirstUnsent(st.bpeer) IN
         IF x = 0 THEN st
         ELSE LET j == sfd[i]
                  m == [t |-> "BATCH", ser |-> dser, b |-> x,
                        fps |-> Range(SubSeq(dsearch.order, st.fpsSent[i] + 1, Len(dsearch.order))),
                        sts |-> DLevels[lv][x], res |-> <<>>, from |-> 0]
              IN [st EXCEPT !.bpeer[x] = i, !.held[i] = @ + 1,
                            !.c2w[j] = Append(@, m),
                            !.fpsSent[i] = Len(dsearch.order),
                            !.sentTo[x] = <<dser, j>>]
RECURSIVE SendFrom(_, _)
SendFrom(st, i) == IF i > NJ THEN st ELSE SendFrom(SendOne(SendOne(st, i), i), i + 1)

DistLoop ==
    /\ dph = "loop"
    /\ LET st == SendFrom([bpeer |-> bpeer, held |-> held, c2w |-> c2w,
                           fpsSent |-> fpsSent, sentTo |-> sentTo], 1)
           ready == \E i \in DSlots : sready[i]
       IN /\ bpeer' = st.bpeer /\ held' = st.held /\ c2w' = st.c2w
          /\ fpsSent' = st.fpsSent /\ sentTo' = st.sentTo
          /\ dph' = IF st.bpeer[cb] = -2 \/ (st.bpeer[cb] = -1 /\ ~ready)   \* C:28331
                    THEN "merge" ELSE "poll"
    /\ UNCHANGED <<lv, cb, dser, bres, bfrom, sfd, sready, wst, w2c, known,
                   dsearch, mlog, dck, dkills>>

\* dist_poll (C:28177-28219), one call: accept every pending connection
\* into the lowest free slot (C:28184-28193); for each slot open before
\* those accepts, a closed connection is dropped, what came with its EOF
\* discarded, its batches sent again (dist_drop C:28129-28136); else every
\* whole frame is handled (dist_handle C:28148-28175): HELLO -> SPEC,
\* READY -> ready, DONE -> held--, kept only if its serial is the level's
\* and the batch is still this slot's (C:28165-28171).
Handle(st, i, m) ==
    CASE m.t = "HELLO" -> [st EXCEPT !.c2w[sfd[i]] = Append(@, Msg("SPEC"))]
      [] m.t = "READY" -> [st EXCEPT !.sready[i] = TRUE]
      [] m.t = "DONE"  ->
            IF m.ser = dser /\ m.b \in 1..DMaxNB /\ st.bpeer[m.b] = i
            THEN [st EXCEPT !.held[i] = @ - 1, !.bres[m.b] = m.res,
                            !.bpeer[m.b] = -2, !.bfrom[m.b] = <<m.ser, m.from>>]
            ELSE [st EXCEPT !.held[i] = @ - 1]
      [] OTHER -> st
RECURSIVE HandleAll(_, _, _, _)
HandleAll(st, i, ms, n) == IF n > Len(ms) THEN st ELSE HandleAll(Handle(st, i, ms[n]), i, ms, n + 1)
Drop(st, i, j) ==
    [st EXCEPT !.sfd[i] = 0, !.sready[i] = FALSE, !.held[i] = 0, !.fpsSent[i] = 0,
               !.bpeer = [b \in DOMAIN st.bpeer |-> IF st.bpeer[b] = i THEN -1 ELSE st.bpeer[b]],
               !.w2c[j] = <<>>, !.c2w[j] = <<>>]
\* What a poll reads has arrived: TCP delivers each connection in order,
\* not at once.  n[i] is how many of slot i's frames came, or -1 for its
\* EOF (its worker gone): the frames that came with an EOF are discarded
\* (dist_drop before dist_handle, C:28204).  m is how many of the pending
\* connections the listener holds, in the order they completed.
PollSlot(st, i, n) ==
    IF sfd[i] = 0 THEN st
    ELSE LET j == sfd[i] IN
         IF n[i] = -1 THEN Drop(st, i, j)
         ELSE [HandleAll(st, i, SubSeq(w2c[j], 1, n[i]), 1)
                 EXCEPT !.w2c[j] = SubSeq(w2c[j], n[i] + 1, Len(w2c[j]))]
RECURSIVE PollFrom(_, _, _)
PollFrom(st, i, n) == IF i > NJ THEN st ELSE PollFrom(PollSlot(st, i, n), i + 1, n)
Joining(sf) == {j \in DWorkers : Connected(j) /\ ~(\E i \in DSlots : sf[i] = j)}
RECURSIVE AcceptFrom(_, _, _)
AcceptFrom(sf, j, m) ==
    IF j > NJ \/ m = 0 THEN sf
    ELSE IF j \in Joining(sf)
         THEN AcceptFrom([sf EXCEPT ![Min({i \in DSlots : sf[i] = 0})] = j], j + 1, m - 1)
         ELSE AcceptFrom(sf, j + 1, m)

DistPollUpTo(n, m) ==
    /\ dph \in {"wait", "poll"}
    /\ \A i \in DSlots : n[i] = -1 => sfd[i] # 0 /\ wst[sfd[i]] = "gone"
    /\ LET st == PollFrom([sfd |-> sfd, sready |-> sready, held |-> held,
                           fpsSent |-> fpsSent, bpeer |-> bpeer, bres |-> bres,
                           bfrom |-> bfrom, c2w |-> c2w, w2c |-> w2c], 1, n)
       IN /\ sfd' = AcceptFrom(st.sfd, 1, m)
          /\ sready' = st.sready /\ held' = st.held /\ fpsSent' = st.fpsSent
          /\ bpeer' = st.bpeer /\ bres' = st.bres /\ bfrom' = st.bfrom
          /\ c2w' = st.c2w /\ w2c' = st.w2c
    /\ dph' = IF dph = "poll" THEN "loop" ELSE "wait"
    /\ UNCHANGED <<lv, cb, dser, sentTo, wst, known, dsearch, mlog, dck, dkills>>

\* Model checking reads all that was sent: what is still in flight is the
\* same as the worker's send, leave or connect taken after the poll, since
\* a worker's steps read only c2w.
Arrived == [i \in DSlots |-> IF sfd[i] = 0 THEN 0
                             ELSE IF wst[sfd[i]] = "gone" THEN -1
                             ELSE Len(w2c[sfd[i]])]
DistPoll == DistPollUpTo(Arrived, NJ)

\* The batch b: expanded alone if no worker holds it (C:28337-28338), else
\* merged in order (dist_merge C:28267-28301): an unclean state expanded
\* again, a clean one's successors added unless found (C:28293).
RECURSIVE MergeRes(_, _, _, _, _)
MergeRes(a, sts, res, i, tag) ==
    IF i > Len(sts) THEN a
    ELSE IF ~res[i].clean THEN MergeRes(AddFps(a, sts[i], 1, tag), sts, res, i + 1, tag)
    ELSE MergeRes(AddFps(a, res[i].new, 1, tag), sts, res, i + 1, tag)

DistMerge ==
    /\ dph = "merge"
    /\ dsearch' = IF bpeer[cb] = -1
                  THEN AddStates(dsearch, DLevels[lv][cb], 1, <<lv, cb>>)       \* C:28337-28338
                  ELSE MergeRes(dsearch, DLevels[lv][cb], bres[cb], 1, <<lv, cb>>)   \* C:28339
    /\ bpeer' = [bpeer EXCEPT ![cb] = -2]                               \* C:28340
    /\ mlog' = Append(mlog, <<lv, cb>>)
    /\ dph' = "after"
    /\ UNCHANGED <<lv, cb, dser, bres, bfrom, sentTo, sfd, sready, held, fpsSent,
                   wst, c2w, w2c, known, dck, dkills>>

NextPos == IF cb + 1 > DNB(lv) THEN <<lv + 1, 1>> ELSE <<lv, cb + 1>>
Advance ==
    /\ lv' = NextPos[1] /\ cb' = NextPos[2]
    /\ dph' = IF cb + 1 > DNB(lv) THEN "level" ELSE "loop"

\* checkpoint_due(end) after each batch (C:28343): when due, a checkpoint
\* of the search with `next` the batch's end.
DistCheckpoint ==
    /\ dph = "after"
    /\ dck' = [lv |-> NextPos[1], cb |-> NextPos[2], dsearch |-> dsearch, mlog |-> mlog]
    /\ Advance
    /\ UNCHANGED <<dser, bpeer, bres, bfrom, sentTo, sfd, sready, held, fpsSent,
                   wst, c2w, w2c, known, dsearch, mlog, dkills>>
DistNoCheckpoint ==
    /\ dph = "after"
    /\ Advance
    /\ UNCHANGED <<dser, bpeer, bres, bfrom, sentTo, sfd, sready, held, fpsSent,
                   wst, c2w, w2c, known, dsearch, mlog, dck, dkills>>

\* The coordinator is killed: each worker reads EOF and exits 0 (C:28537, D-19).
DistKill ==
    /\ dph \notin {"done", "killed"}
    /\ dph' = "killed"
    /\ dkills' = dkills + 1
    /\ wst' = [j \in DWorkers |-> IF wst[j] = "off" THEN "off" ELSE "gone"]
    /\ sfd' = [i \in DSlots |-> 0]
    /\ sready' = [i \in DSlots |-> FALSE]
    /\ held' = [i \in DSlots |-> 0]
    /\ UNCHANGED <<lv, cb, dser, bpeer, bres, bfrom, sentTo, fpsSent, c2w, w2c,
                   known, dsearch, mlog, dck>>

\* -recover with -coordinator (C:28935-29012, 29555): the search as the
\* checkpoint has it; the level resumes at its next state, after dist_wait;
\* the workers are new processes that join.
DistRecover ==
    /\ dph = "killed"
    /\ dck # NoDck
    /\ lv' = dck.lv /\ cb' = dck.cb
    /\ dsearch' = dck.dsearch /\ mlog' = dck.mlog
    /\ dser' = 0
    /\ bpeer' = [b \in 1..DMaxNB |-> -2]
    /\ fpsSent' = [i \in DSlots |-> 0]
    /\ dph' = "wait"
    /\ UNCHANGED <<bres, bfrom, sentTo, sfd, sready, held, wst, c2w, w2c, known, dck, dkills>>

\* ---- a joined worker (dist_join C:28544-28640, dist_serve C:28492-28539)
\* It connects (the kernel completes the handshake; accept comes later)
\* and sends HELLO (C:28584-28586).
JoinConnect(j) ==
    /\ wst[j] = "off"
    /\ dph \notin {"done", "killed"}
    /\ wst' = [wst EXCEPT ![j] = "conn"]
    /\ w2c' = [w2c EXCEPT ![j] = <<Msg("HELLO")>>]
    /\ UNCHANGED <<coordVars, c2w, known>>

\* It reads SPEC (blocking dist_recv) and loads the model (C:28589-28630).
WorkerGetSpec(j) ==
    /\ wst[j] = "conn" /\ c2w[j] # <<>> /\ Head(c2w[j]).t = "SPEC"
    /\ c2w' = [c2w EXCEPT ![j] = Tail(@)]
    /\ wst' = [wst EXCEPT ![j] = "loading"]
    /\ UNCHANGED <<coordVars, w2c, known>>

\* The model loaded, it says READY (dist_serve C:28494-28497).
WorkerReady(j) ==
    /\ wst[j] = "loading"
    /\ wst' = [wst EXCEPT ![j] = "serving"]
    /\ w2c' = [w2c EXCEPT ![j] = Append(@, Msg("READY"))]
    /\ UNCHANGED <<coordVars, c2w, known>>

\* A BATCH: its fingerprints join dist_known (C:28519); each state expanded
\* (dist_expand C:28442-28488, dist_emit C:28412-28439): a successor in
\* dist_known or sent already this batch is not sent; an unclean state
\* sends nothing and its sent ones are rolled back (C:28473-28481).
\* U: the states that give back (a Print, a new string, an error, ...).
RECURSIVE NewOf(_, _, _)
NewOf(s, j, kn) == IF j > Len(s) THEN <<>>
                   ELSE IF s[j] \in kn THEN NewOf(s, j + 1, kn)
                   ELSE <<s[j]>> \o NewOf(s, j + 1, kn \cup {s[j]})
RECURSIVE Serve(_, _, _, _)
Serve(sts, i, kn, U) ==
    IF i > Len(sts) THEN <<>>
    ELSE IF i \in U THEN <<[clean |-> FALSE, new |-> <<>>]>> \o Serve(sts, i + 1, kn, U)
    ELSE LET nw == NewOf(sts[i], 1, kn)
         IN <<[clean |-> TRUE, new |-> nw]>> \o Serve(sts, i + 1, kn \cup Range(nw), U)

WorkerServeU(j, U) ==
    /\ wst[j] = "serving" /\ c2w[j] # <<>> /\ Head(c2w[j]).t = "BATCH"
    /\ LET m == Head(c2w[j])
           kn == known[j] \cup m.fps
       IN /\ U \subseteq DOMAIN m.sts
          /\ known' = [known EXCEPT ![j] = kn]
          /\ w2c' = [w2c EXCEPT ![j] = Append(@, [t |-> "DONE", ser |-> m.ser, b |-> m.b, fps |-> {},
                                                  sts |-> <<>>, res |-> Serve(m.sts, 1, kn, U), from |-> j])]
    /\ c2w' = [c2w EXCEPT ![j] = Tail(@)]
    /\ UNCHANGED <<coordVars, wst>>
WorkerServe(j) == WorkerServeU(j, {})
WorkerServeGiveBack(j) ==
    /\ c2w[j] # <<>>
    /\ \E U \in SUBSET DOMAIN Head(c2w[j]).sts : U # {} /\ WorkerServeU(j, U)

\* It stops answering and keeps its connection (SIGSTOP, a livelock, its
\* machine gone with no FIN): nothing times out (C:28187, D-12).
WorkerSilent(j) ==
    /\ wst[j] = "serving"
    /\ wst' = [wst EXCEPT ![j] = "silent"]
    /\ UNCHANGED <<coordVars, c2w, w2c, known>>

\* It dies or closes its connection: the coordinator reads EOF at a poll.
WorkerLeave(j) ==
    /\ Connected(j)
    /\ wst' = [wst EXCEPT ![j] = "gone"]
    /\ UNCHANGED <<coordVars, c2w, w2c, known>>

CoordStep ==
    \/ DistWaitDone \/ DistLevel \/ DistLoop \/ DistPoll \/ DistMerge
    \/ DistNoCheckpoint
DWorkerStep(j) == WorkerGetSpec(j) \/ WorkerReady(j) \/ WorkerServe(j)

DistNext ==
    \/ CoordStep
    \/ DistCheckpoint \/ DistKill \/ DistRecover
    \/ \E j \in DWorkers : DWorkerStep(j) \/ JoinConnect(j) \/ WorkerServeGiveBack(j)
                           \/ WorkerSilent(j) \/ WorkerLeave(j)

-----------------------------------------------------------------------------
\* Dist invariants

DistTypeOK ==
    /\ dph \in {"wait", "level", "loop", "poll", "merge", "after", "done", "killed"}
    /\ \A j \in DWorkers : wst[j] \in {"off", "conn", "loading", "serving", "silent", "gone"}
    /\ \A i \in DSlots : held[i] \in 0..DHeld

\* Every batch of a level is merged or expanded once, in order.
MergedOnce == mlog = SubSeq(InOrder, 1, Len(mlog))

\* A DONE kept came from the connection the batch was sent to, this level.
AcceptOnlyAssigned ==
    \A b \in 1..DMaxNB : bfrom[b] # <<0, 0>> => bfrom[b] = sentTo[b]

\* A worker skips only what the coordinator has (filter soundness).
KnownSubsetSeen == \A j \in DWorkers : wst[j] # "gone" => known[j] \subseteq dsearch.seen

\* The check ends as one process ends it (docs/manual.md, Workers on other machines).
DistSame == dph = "done" => dsearch = DSequential

\* Liveness: a level started ends while workers answer (D-12); a worker
\* that connects while two batches are left is accepted (D-11).
DistActive == dph \in {"level", "loop", "poll", "merge", "after"}
LevelCompletes == DistActive ~> (dph = "done")
Remaining == Len(InOrder) - Len(mlog)
\* A worker reset at dist_stop, never accepted, was not served.
JoinerServed == \A j \in DWorkers :
    (wst[j] = "conn" /\ ~InSlot(j) /\ Remaining >= 2 /\ DistActive)
        ~> (InSlot(j) \/ (wst[j] = "gone" /\ dph # "done"))

-----------------------------------------------------------------------------
(***************************************************************************)
(*                         RUN  (Scenarios 4, 5)                           *)
(***************************************************************************)
RN == RInit + Len(RParent)
RStates == 1..RN
RPar(s) == RParent[s - RInit]
RECURSIVE RDepth(_)
RDepth(s) == IF s <= RInit THEN 1 ELSE RDepth(RPar(s)) + 1
RKids(s) == SetToSeq({t \in (RInit + 1)..RN : RPar(t) = s})
RLevelEnd(lo) == LET S == {t \in lo..RN : RDepth(t) # RDepth(lo)} IN IF S = {} THEN RN + 1 ELSE Min(S)

VARIABLES
    rpc,            \* the search: init, level, parallel, serial, levelEnd, due, ckWrite, ckClose, end
    rproc,          \* the process: running, killed, ok, err
    rn, rnext,      \* nstates; the first state not expanded (the queue's head)
    rhalf, rpos,    \* each state's store half ("lo" the search's, "hi" the workers') and offset in it
    rnlo, rnhi,     \* store.n; control->encoded - cap
    rgoneLo, rgoneHi, rgoneStates,  \* gone_low, gone_high, gone_states (C:28896-28910)
    rzero,          \* the states whose bytes let_go punched (zeros)
    rbad,           \* a punched state was expanded: the report is wrong
    rnw, rmeta,     \* this run's nworkers and -metadir
    rdue,           \* <<next, where to go on>> of a checkpoint_due call
    rdisk, rtmp,    \* this run's checkpoint (committed) or NoSnap, checkpoint.tmp
    rlast,          \* the last checkpoint this run committed (history)
    ravail,         \* checkpoints left in the directories of killed runs
    rregs           \* the unsaved field: expansions counted in this process

runVars == <<rpc, rproc, rn, rnext, rhalf, rpos, rnlo, rnhi, rgoneLo, rgoneHi,
             rgoneStates, rzero, rbad, rnw, rmeta, rdue, rdisk, rtmp, rlast,
             ravail, rregs>>
storeVars == <<rn, rhalf, rpos, rnlo, rnhi>>
goneVars == <<rgoneLo, rgoneHi, rgoneStates, rzero>>
ckVars == <<rdisk, rtmp, rlast, ravail>>

NoSnap == [next |-> 0, n |-> 0, off |-> [s \in RStates |-> 0], nlo |-> 0, zero |-> {},
          goneStates |-> 0, complete |-> FALSE]

RunInit ==
    /\ rpc = "init" /\ rproc = "running"
    /\ rn = 0 /\ rnext = 1
    /\ rhalf = [s \in RStates |-> "none"]
    /\ rpos = [s \in RStates |-> 0]
    /\ rnlo = 0 /\ rnhi = 0
    /\ rgoneLo = 0 /\ rgoneHi = 0 /\ rgoneStates = 1 /\ rzero = {}
    /\ rbad = FALSE
    /\ rnw = RNw0 /\ rmeta = RMetadir0
    /\ rdue = <<0, "none">>
    /\ rdisk = NoSnap /\ rtmp = "none" /\ rlast = NoSnap /\ ravail = {}
    /\ rregs = 0

\* States t added in order, each to the half H(t) says: the search appends
\* to its own half in that order (region_put C:27345-27353).  The workers
\* settle into chunks of the upper half that each keeps across levels
\* (C:27355-27363, 27487-27500), so a state takes any free place there,
\* R[t], below states of earlier levels too; rnhi is the extent used.
\* Only the order in each half matters (let_go, checkpoint_off).
RECURSIVE AddRun(_, _, _, _)
AddRun(st, ts, H, R) ==
    IF ts = <<>> THEN st
    ELSE LET t == Head(ts) IN
         AddRun(IF H[t] = "lo"
                THEN [st EXCEPT !.half[t] = "lo", !.pos[t] = st.nlo, !.nlo = @ + 1, !.n = @ + 1]
                ELSE [st EXCEPT !.half[t] = "hi", !.pos[t] = R[t], !.nhi = Max({@, R[t] + 1}), !.n = @ + 1],
                Tail(ts), H, R)
HiNew(ts, H) == {ts[x] : x \in DOMAIN ts} \cap {t \in RStates : H[t] = "hi"}
\* The places the workers' new states can take: distinct, and free.
Ranks(ts, H) ==
    LET S == HiNew(ts, H)
        free == (0..(RN - 1)) \ {rpos[t] : t \in {x \in 1..rn : rhalf[x] = "hi"}}
    IN {R \in [S -> free] : \A x, y \in S : x # y => R[x] # R[y]}
InIndexOrder(ts, H) ==
    LET S == HiNew(ts, H) IN [t \in S |-> rnhi + Cardinality({x \in S : x < t})]
StoreSt == [half |-> rhalf, pos |-> rpos, nlo |-> rnlo, nhi |-> rnhi, n |-> rn]
SetStore(st) == /\ rhalf' = st.half /\ rpos' = st.pos /\ rnlo' = st.nlo /\ rnhi' = st.nhi /\ rn' = st.n

\* let_go(next) (C:28896-28910), with -metadir and no temporal property
\* (queue_only C:29576): with one process the store is taken to grow with
\* the state index, so all below state_off(next) goes (C:28898); with
\* workers each half below its least unexpanded state (C:28900-28904).
\* (The 1 MB rounding, C:28906, is left out: a unit here is a megabyte.)
LetGoLow(next) ==
    IF rnw <= 1
    THEN IF next <= rn THEN rpos[next] ELSE rnlo
    ELSE Min({rnlo} \cup {rpos[s] : s \in {t \in next..rn : rhalf[t] = "lo"}})
LetGoHigh(next) ==
    IF rnw <= 1 THEN 0
    ELSE Min({rnhi} \cup {rpos[s] : s \in {t \in next..rn : rhalf[t] = "hi"}})
LetGo(next) ==
    IF ~rmeta \/ next <= rgoneStates
    THEN UNCHANGED goneVars
    ELSE LET low == LetGoLow(next)
             high == LetGoHigh(next)
             lo1 == IF low > rgoneLo THEN low ELSE rgoneLo
             hi1 == IF high > rgoneHi THEN high ELSE rgoneHi
         IN /\ rgoneLo' = lo1
            /\ rgoneHi' = hi1
            /\ rgoneStates' = next
            \* punched: the states stored in the ranges punched now (C:28906-28908);
            \* one a worker writes later below gone_high gets a fresh page
            /\ rzero' = rzero \cup {s \in 1..rn : (rhalf[s] = "lo" /\ rgoneLo <= rpos[s] /\ rpos[s] < lo1)
                                             \/ (rhalf[s] = "hi" /\ rgoneHi <= rpos[s] /\ rpos[s] < hi1)}

\* Init: with workers, its slices computed by the workers settle into
\* their half; a slice the search computes itself, into its own
\* (init_parallel C:28709-28723, merge_init C:27960).
RunInitStates ==
    /\ rpc = "init" /\ rproc = "running"
    /\ \E gb \in SUBSET (1..RInit) :
         /\ (rnw <= 1 \/ RInit < RParallelMin) => gb = 1..RInit
         /\ LET ts == [t \in 1..RInit |-> t]
                H == [t \in RStates |-> IF t \in gb THEN "lo" ELSE "hi"]
            IN SetStore(AddRun(StoreSt, ts, H, InIndexOrder(ts, H)))
    /\ rpc' = "level"
    /\ UNCHANGED <<rproc, rnext, goneVars, rbad, rnw, rmeta, rdue, ckVars, rregs>>

\* search()'s loop (C:29589-29596): past the last state it ends, and
\* leave_run removes the run's files (C:44652, 17623); a level of
\* PARALLEL_LEVEL states or more goes to the workers (expand_level).
RunLevel ==
    /\ rpc = "level" /\ rproc = "running"
    /\ IF rnext > rn
       THEN /\ rproc' = "ok" /\ rpc' = "end"
            /\ rdisk' = NoSnap /\ rtmp' = "none"                         \* leave_run
       ELSE /\ rpc' = IF rnw > 1 /\ RLevelEnd(rnext) - rnext >= RParallelMin THEN "parallel" ELSE "serial"
            /\ UNCHANGED <<rproc, rdisk, rtmp>>
    /\ UNCHANGED <<storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue, rlast, ravail, rregs>>

\* A parallel level: each state's successors are added as it merges, in
\* index order; those of a state the workers expanded were settled into
\* their half, those of a state given back and expanded by the search
\* into its own (merge_level C:27946-27952).  A punched state expanded
\* reads zeros.
RECURSIVE KidsOf(_, _)
KidsOf(lo, hi) == IF lo >= hi THEN <<>> ELSE RKids(lo) \o KidsOf(lo + 1, hi)
\* gb: the states given back (their successors go to the search's half);
\* R: the order the workers settled theirs in.
ParallelKids(gb) ==
    LET hi == RLevelEnd(rnext) IN
    <<KidsOf(rnext, hi), [t \in RStates |-> IF t > RInit /\ RPar(t) \in gb THEN "lo" ELSE "hi"]>>
RunParallelWith(gb, R) ==
    /\ rpc = "parallel" /\ rproc = "running"
    /\ LET hi == RLevelEnd(rnext)
           kids == ParallelKids(gb)
       IN /\ gb \subseteq rnext..(hi - 1)
          /\ R \in Ranks(kids[1], kids[2])
          /\ SetStore(AddRun(StoreSt, kids[1], kids[2], R))
          /\ rbad' = (rbad \/ \E s \in rnext..(hi - 1) : s \in rzero)
          /\ rregs' = IF UnsavedField THEN rregs + (hi - rnext) ELSE rregs
          /\ rnext' = hi
    /\ rpc' = "levelEnd"
    /\ UNCHANGED <<rproc, goneVars, rnw, rmeta, rdue, ckVars>>
RunParallel ==
    \E gb \in SUBSET (rnext..(RLevelEnd(rnext) - 1)) :
        \E R \in Ranks(ParallelKids(gb)[1], ParallelKids(gb)[2]) : RunParallelWith(gb, R)

\* The serial loop (C:29597-29601): expand_state(idx); every 256th, with
\* one process let_go(idx + 1), then checkpoint_due(idx + 1).
RunExpandOne ==
    /\ rpc = "serial" /\ rproc = "running"
    /\ LET s == rnext
           hi == RLevelEnd(rnext)
           periodic == (s - 1) % REvery = REvery - 1                    \* idx % 256 == 255 (0-based idx)
       IN /\ SetStore(AddRun(StoreSt, RKids(s), [t \in RStates |-> "lo"], <<>>))
          /\ rbad' = (rbad \/ s \in rzero)
          /\ rregs' = IF UnsavedField THEN rregs + 1 ELSE rregs
          /\ rnext' = s + 1
          /\ IF periodic
             THEN /\ IF rnw <= 1 THEN LetGo(s + 1) ELSE UNCHANGED goneVars
                  /\ rdue' = <<s + 1, IF s + 1 >= hi THEN "levelEnd" ELSE "serial">>
                  /\ rpc' = "due"
             ELSE /\ UNCHANGED <<goneVars, rdue>>
                  /\ rpc' = IF s + 1 >= hi THEN "levelEnd" ELSE "serial"
    /\ UNCHANGED <<rproc, rnw, rmeta, ckVars>>

\* The level's end (C:29604-29609): live_watch, let_go(lo), checkpoint_due(lo).
RunLevelEnd ==
    /\ rpc = "levelEnd" /\ rproc = "running"
    /\ LetGo(rnext)
    /\ rdue' = <<rnext, "level">>
    /\ rpc' = "due"
    /\ UNCHANGED <<rproc, storeVars, rnext, rbad, rnw, rmeta, ckVars, rregs>>

\* checkpoint_due (C:28915-28923): not due -> go on.
RunCkptSkip ==
    /\ rpc = "due" /\ rproc = "running"
    /\ rpc' = rdue[2]
    /\ UNCHANGED <<rproc, storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue, ckVars, rregs>>

\* checkpoint_write (C:28854-28893): fopen(checkpoint.tmp, "wb") truncates
\* a stale tmp (C:28862).
RunCkptOpen ==
    /\ rpc = "due" /\ rproc = "running"
    /\ rtmp' = "partial"
    /\ rpc' = "ckWrite"
    /\ UNCHANGED <<rproc, storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue,
                   rdisk, rlast, ravail, rregs>>

\* The sections written (C:28864-28881), the file closed (C:28882).
RunCkptWritten ==
    /\ rpc = "ckWrite" /\ rproc = "running"
    /\ rtmp' = "full"
    /\ rpc' = "ckClose"
    /\ UNCHANGED <<rproc, storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue,
                   rdisk, rlast, ravail, rregs>>

\* What the checkpoint holds: the header (next = expanded, gone_states), the
\* records with offsets relaid by checkpoint_off, the search's half first
\* and the workers' after it (C:28850, 28866-28873), the store bytes as they
\* are, punched ones zeros (C:28873).  Not the unsaved field.
CkOff(s) == IF rnw > 1 /\ rhalf[s] = "hi" THEN rnlo + rpos[s] ELSE rpos[s]
Snapshot(next) ==
    [next |-> next, n |-> rn, off |-> [s \in RStates |-> IF s <= rn THEN CkOff(s) ELSE 0],
     nlo |-> rnlo + (IF rnw > 1 THEN rnhi ELSE 0), zero |-> rzero,
     goneStates |-> rgoneStates, complete |-> TRUE]

\* rename(tmp, checkpoint): the commit point (C:28885).
RunCkptRename ==
    /\ rpc = "ckClose" /\ rproc = "running"
    /\ rdisk' = Snapshot(rdue[1])
    /\ rlast' = Snapshot(rdue[1])
    /\ rtmp' = "none"
    /\ rpc' = rdue[2]
    /\ UNCHANGED <<rproc, storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue, ravail, rregs>>

\* fopen, an fwrite, fclose/pclose or rename fails (ENOSPC, quota, gzip):
\* "cannot write", stop(MANYAN_ERROR) (C:28886), and manyan_check's
\* leave_run removes the run directory, the last checkpoint with it
\* (C:44652, 17623-17634): D-28.
RunCkptFail ==
    /\ rpc \in {"due", "ckWrite", "ckClose"} /\ rproc = "running"
    /\ rproc' = "err" /\ rpc' = "end"
    /\ rdisk' = NoSnap /\ rtmp' = "none"
    /\ UNCHANGED <<storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue, rlast, ravail, rregs>>

\* Any other error ends the check the same way: out of memory, "too many
\* states" (C:27349), an evaluation error.
RunErrorEnd ==
    /\ rproc = "running"
    /\ rproc' = "err" /\ rpc' = "end"
    /\ rdisk' = NoSnap /\ rtmp' = "none"
    /\ UNCHANGED <<storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue, rlast, ravail, rregs>>

\* SIGKILL/SIGTERM at any point: no handler, nothing removed; the run's
\* directory keeps its checkpoint (and maybe checkpoint.tmp, never read).
RunKill ==
    /\ rproc = "running"
    /\ rproc' = "killed"
    /\ ravail' = IF rdisk # NoSnap THEN ravail \cup {rdisk} ELSE ravail
    /\ UNCHANGED <<rpc, storeVars, rnext, goneVars, rbad, rnw, rmeta, rdue, rdisk, rtmp, rlast, rregs>>

\* -recover DIR (recover C:28935-29012) in a new run, with any worker count
\* and -metadir: the records, the store read into the search's half
\* (store.n = store_n, C:28964-28967), the fingerprints inserted again,
\* gone_states restored (C:29007); gone_low/high start at 0.  Not saved:
\* the unsaved field.  The loop starts at the checkpoint's next (C:29555).
RunRecover ==
    /\ rproc = "killed"
    /\ \E snap \in ravail, nw \in RNwChoices, meta \in RMetadirChoices :
         /\ rn' = snap.n
         /\ rhalf' = [s \in RStates |-> IF s <= snap.n THEN "lo" ELSE "none"]
         /\ rpos' = snap.off
         /\ rnlo' = snap.nlo /\ rnhi' = 0
         /\ rnext' = snap.next
         /\ rgoneStates' = snap.goneStates
         /\ rgoneLo' = 0 /\ rgoneHi' = 0
         /\ rzero' = snap.zero
         /\ rnw' = nw /\ rmeta' = meta
    /\ rproc' = "running" /\ rpc' = "level"
    /\ rdisk' = NoSnap /\ rtmp' = "none" /\ rlast' = NoSnap
    /\ rregs' = 0
    /\ UNCHANGED <<rbad, rdue, ravail>>

RunStep ==
    \/ RunInitStates \/ RunLevel \/ RunParallel \/ RunExpandOne \/ RunLevelEnd
    \/ RunCkptSkip \/ RunCkptWritten \/ RunCkptRename

RunNext ==
    \/ RunStep
    \/ RunCkptOpen \/ RunCkptFail \/ RunErrorEnd \/ RunKill \/ RunRecover

-----------------------------------------------------------------------------
\* Run invariants

RunTypeOK ==
    /\ rproc \in {"running", "killed", "ok", "err"}
    /\ rn \in 0..RN /\ rnext \in 1..(RN + 1)
    /\ rtmp \in {"none", "partial", "full"}

\* let_go never punches a state still to expand (D-22).
NoUnexpandedPunched == \A s \in rzero : s < rnext

\* A complete checkpoint stays usable until a later one replaces it; a
\* failed write or an error end must not remove it (D-28).
GoodCheckpointKept == (rproc = "err" /\ rlast # NoSnap) => rdisk = rlast

\* Only a checkpoint renamed into place is recovered from, never the tmp.
CompleteOrUnused == \A x \in ravail : x.complete

\* A run that ends well, recovered or not, reports what the uninterrupted
\* run reports: no state read from punched bytes, and the unsaved field as
\* one process counts it (RN expansions).
RecoverSame == rproc = "ok" => (~rbad /\ (UnsavedField => rregs = RN))

-----------------------------------------------------------------------------
vars == <<partVars, distVars, runVars>>

Init == PartInit /\ DistInit /\ RunInit

Next ==
    \/ Focus = "part" /\ PartNext /\ UNCHANGED <<distVars, runVars>>
    \/ Focus = "dist" /\ DistNext /\ UNCHANGED <<partVars, runVars>>
    \/ Focus = "run"  /\ RunNext  /\ UNCHANGED <<partVars, distVars>>

Spec == Init /\ [][Next]_vars

TypeOK == PartTypeOK /\ DistTypeOK /\ RunTypeOK

\* base.cfg's inputs, one of each machine: a level whose states all reach
\* new fingerprints, two distributed levels, three initial states.
BaseCases == {[succ |-> << <<1>>, <<1, 2>>, <<2>> >>, known |-> {}, bad |-> {},
               error |-> {}, jitDiff |-> {}]}
BaseDLevels == << << << <<1, 2>> >>, << <<2, 3>> >> >>, << << <<3>> >> >> >>
BaseRParent == <<1, 2, 3, 4>>
=============================================================================
