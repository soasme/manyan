------------------------------ MODULE StoreMachine ------------------------------
(***************************************************************************)
(* Manyan 0.37.0 with -metadir and workers: the store's workers' half, the *)
(* let-go of what was expanded, and a checkpoint that does not write what   *)
(* is below gone_high. Brief Scenario 4, MC-7; D-18 = #1441 (open).        *)
(*                                                                         *)
(* A worker takes a chunk of the half from control->encoded (settle         *)
(* C:31448-31451, STORE_CHUNK C:31222) and writes the states it settles    *)
(* into it in turn. let_go(next) (C:33136-33152) lets go of the half up to *)
(* the least offset of a state not yet expanded, or, with none, up to      *)
(* control->encoded: past the worker's chunk, whose unwritten tail is then *)
(* below gone_high. checkpoint_off (C:33049-33055) treats every byte of    *)
(* the workers' half below gone_high as gone and does not write it, so a   *)
(* state a worker wrote there afterwards is not in the file.               *)
(* Positions are 1..NPos; "unit" is the 1 MB rounding of let_go.           *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    NPos,       \* positions of the workers' half
    Chunk,      \* STORE_CHUNK, in positions
    Unit,       \* the rounding of let_go, in positions (1 = none)
    MaxStates,  \* states the worker writes
    FixLate     \* TRUE: the checkpoint also keeps what was written below gone_high after it was let go (the fix)

VARIABLES
    enc,        \* control->encoded: the front of the half's allocation
    wat, wend,  \* the worker's chunk: next position to write, and its end
    st,         \* st[pos]: the state written there, 0 none or let go
    gh,         \* gone_high, as a count of positions let go
    expd,       \* the states the search has expanded
    late,       \* positions written below gone_high after it was let go
    ckst,       \* the checkpoint's store: what it wrote of the half
    ckNeed,     \* the states not expanded when it was taken, with their positions
    ckHas,      \* a checkpoint exists
    recovered,  \* a run has read the checkpoint
    nid         \* the next state id

storeVars == <<enc, wat, wend, st, gh, expd, late, ckst, ckNeed, ckHas, recovered, nid>>
Pos == 1..NPos
Written == {p \in Pos : st[p] # 0}

StoreInit ==
    /\ enc = 0 /\ wat = 1 /\ wend = 0
    /\ st = [p \in Pos |-> 0]
    /\ gh = 0 /\ expd = {} /\ late = {}
    /\ ckst = [p \in Pos |-> 0] /\ ckNeed = {} /\ ckHas = FALSE /\ recovered = FALSE
    /\ nid = 1

\* atomic_fetch_add(&control->encoded, n) (C:31449)
Alloc ==
    /\ wat > wend /\ enc + Chunk <= NPos /\ ~recovered
    /\ wat' = enc + 1 /\ wend' = enc + Chunk /\ enc' = enc + Chunk
    /\ UNCHANGED <<st, gh, expd, late, ckst, ckNeed, ckHas, recovered, nid>>

\* memcpy(store.s + w_at, ...); the claim's loc (C:31463-31467)
WriteState ==
    /\ wat <= wend /\ nid <= MaxStates /\ ~recovered
    /\ st' = [st EXCEPT ![wat] = nid]
    /\ late' = IF wat <= gh THEN late \cup {wat} ELSE late
    /\ wat' = wat + 1 /\ nid' = nid + 1
    /\ UNCHANGED <<enc, wend, gh, expd, ckst, ckNeed, ckHas, recovered>>

\* the search expands the written states in order (queue_only, BFS)
ExpandState ==
    /\ ~recovered
    /\ \E p \in Written : /\ st[p] \notin expd
                          /\ \A q \in Written : st[q] \notin expd => st[p] <= st[q]
                          /\ expd' = expd \cup {st[p]}
    /\ UNCHANGED <<enc, wat, wend, st, gh, late, ckst, ckNeed, ckHas, recovered, nid>>

\* let_go: high = min(control->encoded, the least offset of an unexpanded state), rounded down (C:33141-33148)
LetGo ==
    /\ ~recovered
    /\ LET unex == {p \in Written : st[p] \notin expd}
           lim == IF unex = {} THEN enc ELSE (CHOOSE m \in unex : \A q \in unex : m <= q) - 1
           high == (lim \div Unit) * Unit
       IN /\ high > gh
          /\ gh' = high
          /\ st' = [p \in Pos |-> IF p <= high THEN 0 ELSE st[p]]    \* punch: the bytes are zero
          /\ late' = {p \in late : p > high}
    /\ UNCHANGED <<enc, wat, wend, expd, ckst, ckNeed, ckHas, recovered, nid>>

\* checkpoint_write: the half below gone_high is not written (C:33049-33055); FixLate keeps the late writes
Checkpoint ==
    /\ ~recovered
    /\ ckst' = [p \in Pos |-> IF p > gh \/ (FixLate /\ p \in late) THEN st[p] ELSE 0]
    /\ ckNeed' = {<<p, st[p]>> : p \in {q \in Written : st[q] \notin expd}}
    /\ ckHas' = TRUE
    /\ UNCHANGED <<enc, wat, wend, st, gh, expd, late, recovered, nid>>

\* kill, -recover: the store is what the checkpoint wrote
StoreRecover ==
    /\ ckHas /\ ~recovered
    /\ st' = ckst /\ recovered' = TRUE
    /\ UNCHANGED <<enc, wat, wend, gh, expd, late, ckst, ckNeed, ckHas, nid>>

StoreExited == recovered /\ UNCHANGED storeVars
StoreNext == Alloc \/ WriteState \/ ExpandState \/ LetGo \/ Checkpoint \/ StoreRecover \/ StoreExited

\* every state record a recovered run reads is the record that was written (MC-7)
StoreBelowGone == recovered => \A e \in ckNeed : st[e[1]] = e[2]
StoreTypeOK == /\ wat >= 1 /\ enc <= NPos /\ gh <= NPos
================================================================================
