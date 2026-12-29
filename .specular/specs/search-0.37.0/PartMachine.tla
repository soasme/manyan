------------------------------ MODULE PartMachine ------------------------------
(***************************************************************************)
(* Manyan 0.37.0 (manyan.c at 7f5bcfa80): one part of a parallel level.   *)
(* Brief Scenarios 1 (registers, tallies, reports), 2 (claims, waiting    *)
(* loops, dead peers) and 7 (JIT load against forked workers); Q1, Q5-Q7. *)
(* Category B inside a message-passing frame: a process per pc, a split   *)
(* at every CAS, and per-process private memory (regs) that is a copy of  *)
(* the search's at fork and reaches the search again only by tallies.     *)
(*                                                                         *)
(* Reuses the oracle style of tests/tla/Workers.tla (Expand, Step,        *)
(* Sequential, claims with takeover). Where it differs from that model:   *)
(*  - registers (TLCSet/TLCGet("all")) per process with the undo of an    *)
(*    unclean expansion, the search's copies (sview), fork-copy, tallies; *)
(*  - worker death at any pc, workers_alive only where the code calls it, *)
(*    the pipe handshake ('x', 't'), SIGPIPE on a write to a dead worker; *)
(*  - settle split in check/CAS and store (WRITING), a claimer that is    *)
(*    unclean when its settle fails, the spin in own();                    *)
(*  - the JIT's load by the search and the re-fork test of run_level;     *)
(*  - the INIT run level that forks before init_slice (D-4).              *)
(* "C:n" is manyan.c line n at 7f5bcfa80.                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    Cases,          \* a set of levels: [succ, fp, known, bad, err, deadlock, view,
                    \*   gate, initSets, invSets, jitDiff, depth (of the part's states: 1 is the initial ones)]
    NW,             \* forked workers: nworkers - 1 (C:31901 want)
    B,              \* BATCH states a batch (C:31987)
    ForkAfterInit,  \* FALSE: the code (workers forked at run_level(INIT), C:32864, before init_slice C:32837)
    Big,            \* a worker's tallies do not fit its results: the 't' handshake (C:31682-31683)
    JitAgrees,      \* the compiled code computes what the interpreter does (D-41 is FALSE)
    MaxJitLoads,    \* loads the JIT may make (jit_loads, C:25284)
    MaxSpills       \* fingerprint spills (fp_spill C:31903, fp_gen)

Search == 0
Workers == 1..NW
Procs == {Search} \cup Workers
None == "none"
NoBatch == -1
Back == -2          \* batches[b].worker < 0: given back (C:31643)
NoPrint == [on |-> FALSE, at |-> 0, total |-> 0]

VARIABLES
    c,              \* the level
    sp,             \* the search's place: initInv, initFork, initTally, start, alive, write, merge, said, done, exited
    nextB, owner, done,   \* control->next; batches[b].worker ("back": given back, C:31642-31644); .done
    results,        \* results[i] of state i: [clean, found] as the merge reads it (C:31986-32012)
    claims,         \* claims[fp] = [owner (state index, 0 none), state, status none/claimed/writing/settled/failed]
    pc, bat, idx, k, found,   \* each process's place: batch, state, successor, its Found list
    wc, okS,        \* w_clean (C:31556) and settle's ok (C:31443)
    regs,           \* private registers of each process: [gate, cnt] (TLCSet cells)
    sview,          \* the search's copy of each worker's registers (registers_of(w+1), C:31707-31717)
    snap,           \* the registers a worker wrote into its results at tallies_out (C:31665-31690)
    alive,          \* a forked worker is alive
    pOut, pIn,      \* from_worker[w] ("", "x", "t") and to_worker[w] ("", "x")
    rd,             \* the worker whose byte the search reads (worker_said, C:31890)
    sb, si,         \* the batch and the state the search merges next
    acc,            \* what the search has merged: [added, status, at, generated]
    printed,        \* the counts the search printed with its error: none or [at, total]
    exitSt,         \* how the search ended
    fpGen, forkedGen,   \* fp_gen and the one the workers were forked with (C:31905)
    jitLoads, fJit  \* jit_loads, and its value when the workers were forked (C:31905, 31807)

partVars == <<c, sp, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS,
              regs, sview, snap, alive, pOut, pIn, rd, sb, si, acc, printed, exitSt,
              fpGen, forkedGen, jitLoads, fJit>>

L == Len(c.succ)
NB == (L + B - 1) \div B
First(b) == (b - 1) * B + 1
Last(b) == IF b * B < L THEN b * B ELSE L
Alive(p) == IF p = Search THEN TRUE ELSE alive[p]
Fps(a) == c.known \cup {c.fp[a.added[j][1]] : j \in DOMAIN a.added}
Range(f) == {f[i] : i \in DOMAIN f}
SumOver(S, f(_)) == LET RECURSIVE Sm(_)
                        Sm(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f(x) + Sm(T \ {x})
                    IN Sm(S)
Total(r, sv) == r[Search].cnt + SumOver(Workers, LAMBDA w : sv[w].cnt)

\* The code a process runs: compiled once the JIT is loaded in its address space
\* (the search at once, a worker if it was forked after the load, C:31905).
Code(p) == IF p = Search THEN jitLoads ELSE fJit
\* D-41-like twin difference, abstracted: compiled code loses the error of a state.
LostErr(p, i) == Code(p) > 0 /\ ~JitAgrees /\ i \in c.jitDiff
Err(p, i) == i \in c.err /\ ~LostErr(p, i)
\* A guard reading TLCGet(1) sees the process's own register (C:16686, 31707)
GateOK(p) == ~c.gate \/ regs[p].gate = 1
Succ(p, i) == IF GateOK(p) THEN c.succ[i] ELSE <<>>
Dead(p, i) == c.deadlock /\ Succ(p, i) = <<>>

(* One process expanding state i after the states before it: the reference, and what the search does itself. *)
RECURSIVE ExpandSc(_, _, _, _)
ExpandSc(a, i, j, sc) ==
    IF a.status # "ok" \/ j > Len(sc) THEN a
    ELSE LET s == sc[j]
             a1 == [a EXCEPT !.generated = @ + 1]
         IN IF c.fp[s] \in Fps(a) THEN ExpandSc(a1, i, j + 1, sc)
            \* the code add_states the successor, then check_step finds the invariant violated (C:29860-29864),
            \* as TLC puts a state in its set before it checks the invariants: the violating state is counted
            ELSE IF s \in c.bad THEN [a1 EXCEPT !.added = Append(@, <<s, i>>), !.status = "invariant", !.at = i]
            ELSE ExpandSc([a1 EXCEPT !.added = Append(@, <<s, i>>)], i, j + 1, sc)
StepI(a, i, errB, sc) ==
    IF a.status # "ok" THEN a
    ELSE IF errB THEN [a EXCEPT !.status = "error", !.at = i]
    ELSE IF c.deadlock /\ sc = <<>> THEN [a EXCEPT !.status = "deadlock", !.at = i]
    ELSE ExpandSc(a, i, 1, sc)
Start == [added |-> <<>>, status |-> "ok", at |-> 0, generated |-> 0]
RECURSIVE Sequential(_)
Sequential(i) == IF i = 0 THEN Start ELSE StepI(Sequential(i - 1), i, i \in c.err, c.succ[i])

AllFps == {c.fp[s] : s \in UNION {Range(c.succ[i]) : i \in DOMAIN c.succ}}
Reg0 == [gate |-> 0, cnt |-> 0]

PartInit ==
    /\ c \in Cases
    /\ sp = IF ForkAfterInit THEN "initInv" ELSE "initFork"
    /\ nextB = 1
    /\ owner = [b \in 1..NB |-> NoBatch]
    /\ done = [b \in 1..NB |-> FALSE]
    /\ results = [i \in 1..L |-> [clean |-> FALSE, found |-> <<>>]]
    /\ claims = [fp \in AllFps |-> [owner |-> 0, state |-> 0, status |-> "none"]]
    /\ pc = [p \in Procs |-> IF p = Search THEN "idle" ELSE "unforked"]
    /\ bat = [p \in Procs |-> 0]
    /\ idx = [p \in Procs |-> 0]
    /\ k = [p \in Procs |-> 0]
    /\ found = [p \in Procs |-> <<>>]
    /\ wc = [p \in Procs |-> TRUE]
    /\ okS = [p \in Procs |-> TRUE]
    /\ regs = [p \in Procs |-> Reg0]
    /\ sview = [w \in Workers |-> Reg0]
    /\ snap = [w \in Workers |-> Reg0]
    /\ alive = [w \in Workers |-> TRUE]
    /\ pOut = [w \in Workers |-> ""]
    /\ pIn = [w \in Workers |-> ""]
    /\ rd = 1
    /\ sb = 1 /\ si = 1
    /\ acc = Start
    /\ printed = NoPrint
    /\ exitSt = None
    /\ fpGen = 0 /\ forkedGen = 0
    /\ jitLoads = 0 /\ fJit = 0

-----------------------------------------------------------------------------
(* ---- INIT run level: the workers are forked first (C:32864), then the search runs
   the initial states' invariant (init_slice C:32837), which sets every register in
   the search's memory only (register_set C:16686), and then tallies_back overwrites
   its copies with the workers' own (C:31707-31717). ---- *)

\* An invariant or CONSTRAINT with TLCSet, evaluated by the search on an initial state.
InitInvariant ==
    /\ sp = "initInv"
    /\ IF c.initSets
       THEN /\ regs' = [regs EXCEPT ![Search].gate = 1]
            /\ sview' = [w \in Workers |-> [sview[w] EXCEPT !.gate = 1]]
       ELSE UNCHANGED <<regs, sview>>
    /\ sp' = IF ForkAfterInit THEN "initFork" ELSE "initTally"
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* start_workers (C:31796-31825): a copy of the parent's memory, registers included.
StartWorkers ==
    /\ regs' = [p \in Procs |-> IF p = Search THEN regs[p] ELSE sview[p]]
    /\ pc' = [p \in Procs |-> IF p = Search THEN pc[p] ELSE "sleep"]
    /\ alive' = [w \in Workers |-> TRUE]
    /\ pOut' = [w \in Workers |-> ""] /\ pIn' = [w \in Workers |-> ""]
    /\ forkedGen' = fpGen /\ fJit' = jitLoads

InitFork ==
    /\ sp = "initFork"
    /\ StartWorkers
    /\ sp' = IF ForkAfterInit THEN "initTally" ELSE "initInv"
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, sview, snap,
                   rd, sb, si, acc, printed, exitSt, fpGen, jitLoads>>

InitTallies ==
    /\ sp = "initTally"
    /\ sview' = [w \in Workers |-> regs[w]]
    /\ sp' = "start"
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

-----------------------------------------------------------------------------
(* ---- run_level (C:31900-31946), up to the merge ---- *)

\* fp_spill at the top of run_level (C:31903); refused while intern_frozen (C:20724)
FpSpill ==
    /\ sp = "start" /\ fpGen < MaxSpills
    /\ fpGen' = fpGen + 1
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, exitSt, forkedGen, jitLoads, fJit>>

\* jit_expanding(lo) at C:31904 and, in the search's expand_one, C:31122: a build that
\* finished is loaded into the search's address space, not the workers'.
JitLoad ==
    /\ sp \in {"start", "merge"} /\ pc[Search] = "idle" /\ jitLoads < MaxJitLoads
    /\ jitLoads' = jitLoads + 1
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, fJit>>

\* C:31905: stop_workers() and start_workers() when fp_gen or the JIT changed.
RunLevelPrologue ==
    /\ sp = "start"
    /\ IF fpGen # forkedGen \/ fJit # jitLoads
       THEN StartWorkers
       ELSE UNCHANGED <<regs, pc, alive, pOut, pIn, forkedGen, fJit>>
    /\ sp' = "alive"
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, sview, snap,
                   rd, sb, si, acc, printed, exitSt, fpGen, jitLoads>>

Leave(st) == sp' = "exited" /\ exitSt' = st

\* workers_alive() before the writes (C:31926): a dead child ends the search 255 (C:31472-31476)
AliveCheck ==
    /\ sp = "alive"
    /\ IF \E w \in Workers : ~alive[w]
       THEN Leave("error255") /\ UNCHANGED rd
       ELSE sp' = "write" /\ rd' = 1 /\ UNCHANGED exitSt
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, sb, si, acc, printed, fpGen, forkedGen, jitLoads, fJit>>

\* write(to_worker[i], 'x') (C:31927-31929). SIGPIPE is not ignored for these pipes (D-9).
WriteX ==
    /\ sp = "write"
    /\ IF alive[rd]
       THEN /\ pIn' = [pIn EXCEPT ![rd] = "x"]
            /\ IF rd = NW THEN sp' = "merge" /\ rd' = 1 ELSE sp' = "write" /\ rd' = rd + 1
            /\ UNCHANGED exitSt
       ELSE Leave("sigpipe") /\ UNCHANGED <<pIn, rd>>
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, sb, si, acc, printed, fpGen, forkedGen, jitLoads, fJit>>

\* worker_main's read(to_worker) (C:31729)
WorkerWake(w) ==
    /\ sp # "exited" /\ alive[w] /\ pc[w] = "sleep" /\ pIn[w] = "x"
    /\ pIn' = [pIn EXCEPT ![w] = ""]
    /\ pc' = [pc EXCEPT ![w] = "idle"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

-----------------------------------------------------------------------------
(* ---- expand_batch (C:31637-31660), worker_expand (C:31551-31596), worker_emit (C:31509-31549) ---- *)

Waiting == sp = "merge" /\ acc.status = "ok" /\ sb <= NB /\ ~done[sb]

\* b = fetch_add(&control->next, 1) (C:31638); a batch given back when results are full (C:31642-31644)
Take(p) ==
    /\ sp # "exited" /\ Alive(p) /\ pc[p] = "idle" /\ nextB <= NB
    /\ p = Search => Waiting
    /\ nextB' = nextB + 1
    /\ \/ /\ owner' = [owner EXCEPT ![nextB] = Back]
          /\ done' = [done EXCEPT ![nextB] = TRUE]
          /\ pc' = [pc EXCEPT ![p] = IF p = Search THEN "idle" ELSE "tally"]
          /\ UNCHANGED <<bat, idx>>
       \/ /\ owner' = [owner EXCEPT ![nextB] = p]
          /\ pc' = [pc EXCEPT ![p] = "state"]
          /\ bat' = [bat EXCEPT ![p] = nextB]
          /\ idx' = [idx EXCEPT ![p] = First(nextB)]
          /\ UNCHANGED done
    /\ UNCHANGED <<c, sp, results, claims, k, found, wc, okS, regs, sview, snap, alive, pOut, pIn, rd,
                   sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* b >= nbatches: expand_batch returns 0 and the worker ends its part (C:31639)
EndBatches(w) ==
    /\ sp # "exited" /\ alive[w] /\ pc[w] = "idle" /\ nextB > NB
    /\ pc' = [pc EXCEPT ![w] = "tally"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* The state's end: its results, and its register write, which a clean expansion keeps (C:31587)
\* and an unclean one undoes with registers_kept(0).
Finish(p, clean) ==
    /\ results' = [results EXCEPT ![idx[p]] = [clean |-> clean, found |-> IF clean THEN found[p] ELSE <<>>]]
    /\ regs' = IF clean THEN [regs EXCEPT ![p].cnt = @ + 1] ELSE regs
    /\ idx' = [idx EXCEPT ![p] = @ + 1]
    /\ pc' = [pc EXCEPT ![p] = "state"]

NextState(p) ==
    /\ sp # "exited" /\ Alive(p) /\ pc[p] = "state"
    /\ IF idx[p] > Last(bat[p])
       THEN /\ done' = [done EXCEPT ![bat[p]] = TRUE]
            /\ pc' = [pc EXCEPT ![p] = "idle"]
            /\ UNCHANGED <<results, regs, idx, k, found, wc>>
       ELSE /\ wc' = [wc EXCEPT ![p] = TRUE]
            /\ IF Err(p, idx[p])
               THEN Finish(p, FALSE) /\ UNCHANGED <<done, k, found>>
               ELSE /\ pc' = [pc EXCEPT ![p] = "succ"]
                    /\ k' = [k EXCEPT ![p] = 1]
                    /\ found' = [found EXCEPT ![p] = <<>>]
                    /\ UNCHANGED <<done, results, regs, idx>>
    /\ UNCHANGED <<c, sp, nextB, owner, claims, bat, okS, sview, snap, alive, pOut, pIn, rd, sb, si, acc,
                   printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* The next successor (C:31509-31549): a fingerprint in the table, or new: claim (C:31415-31430),
\* own with takeover under VIEW/SYMMETRY (C:31479-31487). A worker may give up (results or claim table full).
Successor(p) ==
    /\ sp # "exited" /\ Alive(p) /\ pc[p] = "succ"
    /\ LET i == idx[p]
           sc == Succ(p, i)
           s == sc[k[p]]
           fp == c.fp[s]
           cl == claims[fp]
           Record(kind) == found' = [found EXCEPT ![p] = Append(@, [fp |-> fp, kind |-> kind])]
           mine == cl.owner = 0 \/ (c.view /\ cl.owner > i)
       IN IF k[p] > Len(sc)
          THEN Finish(p, wc[p] /\ ~Dead(p, i)) /\ UNCHANGED <<claims, k, found>>
          ELSE \/ Finish(p, FALSE) /\ UNCHANGED <<claims, k, found>>
               \/ /\ fp \in Fps(acc)
                  /\ Record("seen") /\ k' = [k EXCEPT ![p] = @ + 1]
                  /\ UNCHANGED <<claims, results, regs, idx, pc>>
               \/ /\ fp \notin c.known
                  /\ IF mine /\ cl.status = "writing"
                     THEN /\ pc' = [pc EXCEPT ![p] = "spin"]    \* own(): while WRITING, workers_alive() (C:31483)
                          /\ UNCHANGED <<claims, k, found>>
                     ELSE /\ IF mine
                             THEN /\ claims' = [claims EXCEPT ![fp] = [owner |-> i, state |-> s, status |-> "claimed"]]
                                  /\ pc' = [pc EXCEPT ![p] = "settle1"]
                                  /\ UNCHANGED k
                             ELSE /\ k' = [k EXCEPT ![p] = @ + 1]
                                  /\ UNCHANGED <<claims, pc>>
                          /\ Record("new")
                  /\ UNCHANGED <<results, regs, idx>>
    /\ UNCHANGED <<c, sp, nextB, owner, done, bat, wc, okS, sview, snap, alive, pOut, pIn, rd, sb, si, acc,
                   printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* The spin ends when the claim is no longer WRITING. In a worker nforked is 0, so
\* workers_alive() does nothing there (C:31472): a writer that died is waited for forever.
SpinOwn(p) ==
    /\ sp # "exited" /\ Alive(p) /\ pc[p] = "spin"
    /\ LET s == Succ(p, idx[p])[k[p]] IN claims[c.fp[s]].status # "writing"
    /\ pc' = [pc EXCEPT ![p] = "succ"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* settle (C:31439-31468), first half: the invariants run with settling=1 (a TLCSet or Print
\* there is worker_cannot: not ok), the claimer is unclean when not ok (C:31457), and the owner
\* word goes CLAIMED -> WRITING by CAS, which fails if an earlier state took the claim.
Settle1(p) ==
    /\ sp # "exited" /\ Alive(p) /\ pc[p] = "settle1"
    /\ LET i == idx[p]
           s == Succ(p, i)[k[p]]
           fp == c.fp[s]
           ok == ~c.invSets /\ s \notin c.bad
           cas == claims[fp].owner = i /\ claims[fp].status = "claimed"
       IN /\ okS' = [okS EXCEPT ![p] = ok]
          /\ wc' = [wc EXCEPT ![p] = wc[p] /\ ok]
          /\ IF cas
             THEN /\ claims' = [claims EXCEPT ![fp].status = "writing"]
                  /\ pc' = [pc EXCEPT ![p] = "settle2"]
                  /\ UNCHANGED k
             ELSE /\ pc' = [pc EXCEPT ![p] = "succ"]
                  /\ k' = [k EXCEPT ![p] = @ + 1]
                  /\ UNCHANGED claims
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, bat, idx, found, regs, sview, snap, alive, pOut, pIn, rd,
                   sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* second half: the encoding in the worker's chunk, then the owner word SETTLED or FAILED (C:31463-31467)
Settle2(p) ==
    /\ sp # "exited" /\ Alive(p) /\ pc[p] = "settle2"
    /\ LET s == Succ(p, idx[p])[k[p]]
           fp == c.fp[s]
       IN claims' = [claims EXCEPT ![fp].status = IF okS[p] THEN "settled" ELSE "failed"]
    /\ k' = [k EXCEPT ![p] = @ + 1]
    /\ pc' = [pc EXCEPT ![p] = "succ"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, bat, idx, found, wc, okS, regs, sview, snap, alive, pOut, pIn,
                   rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* tallies_out (C:31665-31690): the registers go to the results; when they do not fit, 't' and a wait for 'x'
TalliesOut(w) ==
    /\ sp # "exited" /\ alive[w] /\ pc[w] = "tally"
    /\ IF Big
       THEN /\ pOut' = [pOut EXCEPT ![w] = "t"]
            /\ pc' = [pc EXCEPT ![w] = "tallyWait"]
            /\ UNCHANGED snap
       ELSE /\ snap' = [snap EXCEPT ![w] = regs[w]]
            /\ pOut' = [pOut EXCEPT ![w] = "x"]
            /\ pc' = [pc EXCEPT ![w] = "sleep"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, regs, sview, alive, pIn,
                   rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

TalliesWait(w) ==
    /\ sp # "exited" /\ alive[w] /\ pc[w] = "tallyWait" /\ pIn[w] = "x"
    /\ pIn' = [pIn EXCEPT ![w] = ""]
    /\ snap' = [snap EXCEPT ![w] = regs[w]]
    /\ pOut' = [pOut EXCEPT ![w] = "x"]
    /\ pc' = [pc EXCEPT ![w] = "sleep"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, regs, sview, alive,
                   rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

-----------------------------------------------------------------------------
(* ---- merge_level (C:31986-32012), mergeable (C:31839-31848), merge_found (C:31852-31876) ---- *)

\* The search merges state si of batch sb, or expands it itself (given_back++, expand_state).
Merge ==
    /\ sp = "merge" /\ acc.status = "ok" /\ sb <= NB /\ done[sb] /\ pc[Search] = "idle"
    /\ LET r == results[si]
           news == {r.found[j].fp : j \in {j \in DOMAIN r.found : r.found[j].kind = "new"}}
           usable == owner[sb] # Back /\ r.clean /\ \A fp \in news : claims[fp].status # "failed"
           RECURSIVE Merged(_, _)
           Merged(a, j) == IF j > Len(r.found) THEN a
                           ELSE LET fp == r.found[j].fp
                                    a1 == [a EXCEPT !.generated = @ + 1]
                                IN Merged(IF fp \in Fps(a1) THEN a1
                                          ELSE [a1 EXCEPT !.added = Append(@, <<claims[fp].state, si>>)], j + 1)
           a2 == StepI(acc, si, Err(Search, si), Succ(Search, si))
           regs2 == [regs EXCEPT ![Search].cnt = @ + 1]
       IN /\ usable => \A fp \in news : claims[fp].status \notin {"claimed", "writing"}   \* mergeable spins (C:31842)
          /\ IF usable
             THEN /\ acc' = Merged(acc, 1)
                  /\ UNCHANGED <<regs, printed>>
             ELSE /\ acc' = a2
                  /\ regs' = regs2
                  \* expand_one prints its counts here, inside the merge, before tallies_back (C:31146, 17967, 22344)
                  /\ printed' = IF a2.status # "ok" THEN [on |-> TRUE, at |-> si, total |-> Total(regs2, sview)] ELSE printed
    /\ IF si = Last(sb) THEN sb' = sb + 1 /\ si' = si + 1 ELSE si' = si + 1 /\ UNCHANGED sb
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, sview, snap,
                   alive, pOut, pIn, rd, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* The loops that wait call workers_alive(): the done wait (C:31988), mergeable (C:31842), own in the search (C:31483)
SearchWaitsOnPeer ==
    \/ Waiting /\ pc[Search] = "idle"
    \/ /\ sp = "merge" /\ acc.status = "ok" /\ sb <= NB /\ done[sb] /\ pc[Search] = "idle"
       /\ LET r == results[si]
              news == {r.found[j].fp : j \in {j \in DOMAIN r.found : r.found[j].kind = "new"}}
          IN owner[sb] # Back /\ r.clean /\ \E fp \in news : claims[fp].status \in {"claimed", "writing"}
    \/ sp = "merge" /\ pc[Search] = "spin"

WorkersAliveInSearch ==
    /\ sp # "exited" /\ SearchWaitsOnPeer /\ \E w \in Workers : ~alive[w]
    /\ Leave("error255")
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, fpGen, forkedGen, jitLoads, fJit>>

\* The search's report of an error rebuilds the behavior twice (print_trace, then rebuild_for_posts for the
\* POSTCONDITIONs, C:22466-22469): each evaluates Next again along the path, which sets the search's registers again.
\* The violated invariant is on a step from the state (its depth steps, the last one included), a deadlock on the state
\* (depth - 1 steps). An error of Next is left out: the search exits in its report, with no later event to observe.
ReplaySets == IF acc.status = "invariant" THEN 2 * c.depth ELSE IF acc.status = "deadlock" THEN 2 * (c.depth - 1) ELSE 0

\* After the level or its first error the workers take no more batches (C:31933)
Stop ==
    /\ sp = "merge" /\ (sb > NB \/ acc.status # "ok") /\ pc[Search] = "idle"
    /\ sp' = "said" /\ nextB' = NB + 1 /\ rd' = 1
    /\ regs' = [regs EXCEPT ![Search].cnt = @ + ReplaySets]
    /\ UNCHANGED <<c, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, sview, snap, alive,
                   pOut, pIn, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* worker_said(rd) (C:31890-31896): polls for the byte, calling limit_poll but not workers_alive (D-6);
\* EOF of a dead worker with nothing to read ends the search 255; 't' is answered by a write that has
\* no alive check (C:31936, D-9); 'x' is the worker's tallies, which tallies_back takes (C:31693-31718).
WorkerSaid ==
    /\ sp = "said" /\ rd <= NW
    /\ \/ /\ pOut[rd] = "x"
          /\ pOut' = [pOut EXCEPT ![rd] = ""]
          /\ sview' = [sview EXCEPT ![rd] = snap[rd]]     \* overwrites the search's copy
          /\ IF rd = NW THEN sp' = "done" /\ rd' = 1 ELSE sp' = "said" /\ rd' = rd + 1
          /\ UNCHANGED <<pIn, exitSt>>
       \/ /\ pOut[rd] = "t"
          /\ pOut' = [pOut EXCEPT ![rd] = ""]
          /\ IF alive[rd]
             THEN pIn' = [pIn EXCEPT ![rd] = "x"] /\ UNCHANGED <<sp, exitSt, rd>>
             ELSE Leave("sigpipe") /\ UNCHANGED <<pIn, rd>>
          /\ UNCHANGED sview
       \/ /\ pOut[rd] = "" /\ ~alive[rd]
          /\ Leave("error255")
          /\ UNCHANGED <<pOut, pIn, sview, rd>>
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, snap, alive,
                   sb, si, acc, printed, fpGen, forkedGen, jitLoads, fJit>>

StatusOf(a) == CASE a.status = "ok" -> "ok"
                 [] a.status = "invariant" -> "violation"
                 [] a.status = "error" -> "violation"
                 [] OTHER -> "deadlock"

Finished ==
    /\ sp = "done"
    /\ Leave(StatusOf(acc))
    /\ UNCHANGED <<c, nextB, owner, done, results, claims, pc, bat, idx, k, found, wc, okS, regs, sview, snap,
                   alive, pOut, pIn, rd, sb, si, acc, printed, fpGen, forkedGen, jitLoads, fJit>>

Exited == sp = "exited" /\ UNCHANGED partVars

-----------------------------------------------------------------------------
(* ---- Faults ---- *)

\* SIGKILL, SIGSEGV, 'too many strings' exit, OOM at any pc of a forked worker (parts/workers.md 1.6)
WorkerDie(w) ==
    /\ sp \notin {"exited", "done"} /\ alive[w] /\ pc[w] # "unforked"
    /\ alive' = [alive EXCEPT ![w] = FALSE]
    /\ pc' = [pc EXCEPT ![w] = "dead"]
    /\ UNCHANGED <<c, sp, nextB, owner, done, results, claims, bat, idx, k, found, wc, okS, regs, sview, snap,
                   pOut, pIn, rd, sb, si, acc, printed, exitSt, fpGen, forkedGen, jitLoads, fJit>>

\* The steps of the part that react (never bounded in the MC spec)
PartStep(p) == Take(p) \/ NextState(p) \/ Successor(p) \/ SpinOwn(p) \/ Settle1(p) \/ Settle2(p)
WorkerStep(w) == PartStep(w) \/ EndBatches(w) \/ WorkerWake(w) \/ TalliesOut(w) \/ TalliesWait(w)
SearchStep == PartStep(Search) \/ Merge \/ Stop \/ WorkerSaid \/ Finished \/ WorkersAliveInSearch
              \/ InitInvariant \/ InitFork \/ InitTallies \/ RunLevelPrologue \/ AliveCheck \/ WriteX
PartNormal == (\E w \in Workers : WorkerStep(w)) \/ SearchStep \/ FpSpill \/ JitLoad \/ Exited
PartNext == PartNormal \/ (\E w \in Workers : WorkerDie(w))

-----------------------------------------------------------------------------
(* ---- Invariants (brief section 5) ---- *)

Normal == exitSt \in {"ok", "violation", "deadlock"}

\* Q1/E1: the report equals one process's, states, depth (levels), generated, first error
ReportSame == (sp = "exited" /\ Normal) => acc = Sequential(L)
\* what the search printed with its error (-coverage, _POSSIBLE, TLCGet("all")) is what one process would print
PrintedSame == printed.on => printed.total = printed.at
\* every expansion counts once (docs/manual.md:668)
EffectsOnce == (sp = "exited" /\ exitSt = "ok") => Total(regs, sview) = L
\* a register the spec reads is the same in every worker as after one process (Q7)
RegistersSame == (sp = "exited" /\ Normal /\ c.initSets) => \A w \in Workers : regs[w].gate = 1 /\ sview[w].gate = 1
OneClaim == \A fp \in DOMAIN claims : claims[fp].status # "none" => fp \notin c.known
NoSigpipeEnd == exitSt # "sigpipe"
NoCodeMix == sp \in {"merge", "said", "done"} => \A w \in Workers : alive[w] => fJit = jitLoads
\* at the start of a part every process runs the code and the table the search runs (the re-fork test of run_level, C:31905)
ForkMatchesAtStart == sp = "write" => fJit = jitLoads /\ forkedGen = fpGen
WorkersSeeTable == sp \in {"alive", "write", "merge", "said"} => fpGen = forkedGen
HeldPartNever == nextB <= NB + NW + 2   \* structural: take counts stay bounded
PartTypeOK == /\ sp \in {"initInv", "initFork", "initTally", "start", "alive", "write", "merge", "said", "done", "exited"}
              /\ \A p \in Procs : pc[p] \in {"idle", "state", "succ", "spin", "settle1", "settle2", "tally", "tallyWait", "sleep", "unforked", "dead"}
              /\ \A fp \in DOMAIN claims : claims[fp].status \in {"none", "claimed", "writing", "settled", "failed"}

\* NoHangOnDeath, as a deadlock freedom of PartNext (the terminal state stutters) and as a property
Ends == <>(sp = "exited")
\* premise of Ends: the part can end (an invariant that must be violated, so Ends is not vacuous)
PartNeverExits == sp # "exited"
PartFair == (\A w \in Workers : WF_partVars(WorkerStep(w))) /\ WF_partVars(SearchStep)
================================================================================
