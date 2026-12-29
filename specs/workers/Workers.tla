---- MODULE Workers ----
(***************************************************************************)
(* -workers: one level of the search, as the user sees it.                 *)
(*                                                                         *)
(* Worker processes (1..NW) and the search (process 0) take the level's    *)
(* batches. Each batch finds one successor, a state the level has not seen *)
(* (Tgt[b]); the first to reach it makes its claim and settles it: it     *)
(* checks the invariants and writes the encoding, once, in the shared      *)
(* store. Under -symmetry, a view or -coverage (Ranked), the earliest      *)
(* batch to reach a state owns its claim, as one process would find it:    *)
(* an earlier batch takes the claim over, and waits while another worker   *)
(* writes it. The search merges the batches in order, each once its claim  *)
(* is settled; an error it finds ends the level early. It then waits for   *)
(* each worker to say it is idle. A worker can die at any step (SIGKILL,   *)
(* out of memory), holding a claim; the search polls its workers where it  *)
(* waits on a batch, a claim or a worker to say it is idle (CollectPolls;  *)
(* before the fix of #1474 it did not poll in the last, and read only the  *)
(* end of the pipe). A worker cannot poll its sibling, so one that waits   *)
(* on a claim a dead worker holds spins until the search ends it.          *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS NW, NB, Tgt, Ranked, CollectPolls, MaxDeaths, MayFindError

\* Configs: every batch reaches one state; or two do and a third another; or
\* the first one and the last two another.
Shared == <<1, 1, 1>>
Split == <<1, 1, 2>>
Apart == <<1, 2, 2>>

Workers == 1..NW
Procs   == 0..NW
Batches == 1..NB
Targets == {Tgt[b] : b \in Batches}

VARIABLES todo,      \* batches nobody took
          cur,       \* the batch a process runs, 0 for none
          stage,     \* where it is in it
          claim,     \* the claim of each target: its owner batch and state
          writes,    \* how many times each target's encoding was written
          done,      \* the batches finished
          alive,     \* the workers running
          deaths,
          merged,    \* the batches the search merged
          phase,     \* the search: "merge", "collect", "done" or "stopped"
          seen,      \* collect: the workers the search has heard idle
          errored    \* the search found an error

vars == <<todo, cur, stage, claim, writes, done, alive, deaths, merged, phase, seen, errored>>

Init == /\ todo = Batches
        /\ cur = [p \in Procs |-> 0]
        /\ stage = [p \in Procs |-> "idle"]
        /\ claim = [t \in Targets |-> [own |-> 0, st |-> "FREE"]]
        /\ writes = [t \in Targets |-> 0]
        /\ done = {}
        /\ alive = Workers
        /\ deaths = 0
        /\ merged = 0
        /\ phase = "merge"
        /\ seen = 0
        /\ errored = FALSE

Set(f, k, v) == [f EXCEPT ![k] = v]
Tgt_(p) == Tgt[cur[p]]
Running(p) == p = 0 \/ p \in alive

Take(p) == /\ Running(p) /\ stage[p] = "idle" /\ phase = "merge"
           /\ \E b \in todo : /\ todo' = todo \ {b}
                              /\ cur' = Set(cur, p, b)
           /\ stage' = Set(stage, p, "claim")
           /\ UNCHANGED <<claim, writes, done, alive, deaths, merged, phase, seen, errored>>

\* The claim of the state is made if there is none.
Claim(p) == /\ Running(p) /\ stage[p] = "claim"
            /\ LET t == Tgt_(p) IN
               IF claim[t].st = "FREE"
               THEN /\ claim' = Set(claim, t, [own |-> 0, st |-> "CLAIMED"])
                    /\ stage' = Set(stage, p, "own")
               ELSE /\ claim' = claim
                    /\ stage' = Set(stage, p, IF Ranked THEN "own" ELSE "finish")
            /\ UNCHANGED <<todo, cur, writes, done, alive, deaths, merged, phase, seen, errored>>

\* An earlier batch than the owner's takes the claim, and settles it; it waits
\* while the owner writes. An owner no later than this batch is left alone.
Own(p) == /\ Running(p) /\ stage[p] = "own"
          /\ LET t == Tgt_(p)  b == cur[p]  o == claim[t] IN
             IF o.own # 0 /\ o.own <= b
             THEN /\ stage' = Set(stage, p, "finish") /\ claim' = claim
             ELSE /\ o.st # "WRITING"
                  /\ claim' = Set(claim, t, [own |-> b, st |-> "CLAIMED"])
                  /\ stage' = Set(stage, p, "settle")
          /\ UNCHANGED <<todo, cur, writes, done, alive, deaths, merged, phase, seen, errored>>

\* The worker checks the invariants and encodes: it may die here.
Settle(p) == /\ Running(p) /\ stage[p] = "settle"
             /\ stage' = Set(stage, p, "cas")
             /\ UNCHANGED <<todo, cur, claim, writes, done, alive, deaths, merged, phase, seen, errored>>

\* It holds the claim if no earlier batch took it meanwhile.
Cas(p) == /\ Running(p) /\ stage[p] = "cas"
          /\ LET t == Tgt_(p) IN
             IF claim[t] = [own |-> cur[p], st |-> "CLAIMED"]
             THEN /\ claim' = Set(claim, t, [own |-> cur[p], st |-> "WRITING"])
                  /\ stage' = Set(stage, p, "store")
             ELSE /\ claim' = claim
                  /\ stage' = Set(stage, p, "finish")
          /\ UNCHANGED <<todo, cur, writes, done, alive, deaths, merged, phase, seen, errored>>

Store(p) == /\ Running(p) /\ stage[p] = "store"
            /\ LET t == Tgt_(p) IN
               /\ claim' = Set(claim, t, [own |-> cur[p], st |-> "SETTLED"])
               /\ writes' = Set(writes, t, writes[t] + 1)
            /\ stage' = Set(stage, p, "finish")
            /\ UNCHANGED <<todo, cur, done, alive, deaths, merged, phase, seen, errored>>

Finish(p) == /\ Running(p) /\ stage[p] = "finish"
             /\ done' = done \cup {cur[p]}
             /\ cur' = Set(cur, p, 0)
             /\ stage' = Set(stage, p, "idle")
             /\ UNCHANGED <<todo, claim, writes, alive, deaths, merged, phase, seen, errored>>

Die(w) == /\ w \in alive /\ deaths < MaxDeaths
          /\ alive' = alive \ {w}
          /\ deaths' = deaths + 1
          /\ UNCHANGED <<todo, cur, stage, claim, writes, done, merged, phase, seen, errored>>

Dead == Workers \ alive

\* The search merges the next batch once it is done and its claim settled; it
\* may find an error in it, which ends the level.
Merge == /\ phase = "merge" /\ merged < NB
         /\ (merged + 1) \in done
         /\ claim[Tgt[merged + 1]].st = "SETTLED"
         /\ \/ /\ merged' = merged + 1
               /\ phase' = IF merged + 1 = NB THEN "collect" ELSE "merge"
               /\ UNCHANGED <<todo, errored>>
            \/ /\ MayFindError /\ merged' = merged + 1
               /\ phase' = "collect" /\ todo' = {} /\ errored' = TRUE
         /\ UNCHANGED <<cur, stage, claim, writes, done, alive, deaths, seen>>

\* Where the search waits on a batch or a claim, it polls its workers.
Poll == /\ phase = "merge" /\ Dead # {}
        /\ ~((merged + 1) \in done /\ claim[Tgt[merged + 1]].st = "SETTLED")
        /\ phase' = "stopped"
        /\ UNCHANGED <<todo, cur, stage, claim, writes, done, alive, deaths, merged, seen, errored>>

\* It waits for each worker in turn to say it is idle; a dead one's pipe ends,
\* and it polls the others as it waits.
Collect == /\ phase = "collect" /\ seen < NW
           /\ LET w == seen + 1 IN
              IF w \notin alive \/ (CollectPolls /\ Dead # {}) THEN phase' = "stopped" /\ seen' = seen
              ELSE /\ stage[w] = "idle" /\ todo = {}
                   /\ seen' = w /\ phase' = phase
           /\ UNCHANGED <<todo, cur, stage, claim, writes, done, alive, deaths, merged, errored>>

Finished == phase = "collect" /\ seen = NW /\ phase' = "done" /\ UNCHANGED <<todo, cur, stage, claim, writes, done, alive, deaths, merged, seen, errored>>

\* A worker that waits on a claim spins.
Spin == /\ \E p \in Procs : Running(p) /\ stage[p] = "own" /\ claim[Tgt_(p)].st = "WRITING"
                            /\ cur[p] < claim[Tgt_(p)].own
        /\ UNCHANGED vars

Ended == phase \in {"done", "stopped"}

Next == \/ \E p \in Procs : Take(p) \/ Claim(p) \/ Own(p) \/ Settle(p) \/ Cas(p) \/ Store(p) \/ Finish(p)
        \/ \E w \in Workers : Die(w)
        \/ Merge \/ Poll \/ Collect \/ Finished
        \/ Spin
        \/ (Ended /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next /\ ~Spin) 

(* Guarantees *)

MinBatch(t) == CHOOSE b \in Batches : Tgt[b] = t /\ \A c \in Batches : Tgt[c] = t => b <= c

\* A level that ends without a worker lost or an error is what one process finds:
\* each new state settled once, by the earliest batch to reach it under Ranked.
Same == (phase = "done" /\ ~errored) =>
          \A t \in Targets : /\ claim[t].st = "SETTLED"
                             /\ (Ranked => claim[t].own = MinBatch(t))
                             /\ (~Ranked => writes[t] = 1)

\* A state's encoding is written once, but for a claim taken over by an earlier batch.
Once == \A t \in Targets : writes[t] <= (IF Ranked THEN Cardinality({b \in Batches : Tgt[b] = t}) ELSE 1)

\* The level ends, finished or stopped; "stopped" is only for a worker's death.
Stopped == phase = "stopped" => deaths > 0
Finishes == phase = "done" => (errored \/ merged = NB)

\* A worker's death never leaves the search waiting for ever.
Ends == <>Ended

====
