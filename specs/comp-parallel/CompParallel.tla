---- MODULE CompParallel ----
(***************************************************************************)
(* -comp with -workers: the packed search, in parallel, as one process     *)
(* finds it. Workers (1..NW) and the search (0) expand the states of a     *)
(* level in batches of BS, taken by an atomic counter. A successor not      *)
(* seen as the level began is claimed in a shared table, by CAS on its key; *)
(* its claimer checks the invariants and settles the claim. A full table    *)
(* leaves the successor to the search. The search merges the batches in     *)
(* order, each once done, and each edge once its claim is settled: its      *)
(* merge is the sequential search's, so a new state, its parent, the counts *)
(* and the first error are the one process's. A successor outside the      *)
(* layout's bound (Out) is one the engine takes: its state is given back,   *)
(* and the search expands it, at its place in the order.                    *)
(* A worker that dies ends the check.                                       *)
(*                                                                          *)
(* The spec states what the build must keep: each state is expanded once    *)
(* by the batches, the table never drops a state, and the report of a check *)
(* with any workers, whatever the layout and the table, is the one process's.*)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, Sequences, TLC

CONSTANTS NW, BS, Start, Succ, Bad, Out, Cap, MaxDeaths,
          KeepsGivenBack   \* a state given back to the engine is expanded twice: its worker edges stay

Procs == 0..NW
None == 0

Range(q) == {q[i] : i \in 1..Len(q)}
RECURSIVE Concat(_)
Concat(qs) == IF qs = <<>> THEN <<>> ELSE Head(qs) \o Concat(Tail(qs))
\* The edges of a level, in order: each state with each successor.
RECURSIVE Pairs(_, _)
Pairs(s, q) == IF q = <<>> THEN <<>> ELSE <<<<s, Head(q)>>>> \o Pairs(s, Tail(q))
Edges(L) == Concat([i \in 1..Len(L) |-> Pairs(L[i], Succ[L[i]])])
\* The graph of the configs: 1 to 2 and 3, which lead to 4, 5 and 6; 6 is the end.
Graph == (1 :> <<2, 3>> @@ 2 :> <<4, 5>> @@ 3 :> <<5, 6>> @@ 4 :> <<6>> @@ 5 :> <<6, 1>> @@ 6 :> <<>>)

Begin == <<1>>

NoClaims == [t \in DOMAIN Succ |-> "FREE"]

Min(x, y) == IF x < y THEN x ELSE y
Slice(L, b) == SubSeq(L, (b - 1) * BS + 1, Min(Len(L), b * BS))
Batches(L) == (Len(L) + BS - 1) \div BS
BatchEdges(L, b) == Edges(Slice(L, b))
Tag(es, how) == [i \in 1..Len(es) |-> <<es[i][1], es[i][2], how>>]

(*** The one process's search, by edges. ***)
Fresh == [seen |-> Range(Start), gen |-> Len(Start), par |-> {<<t, None>> : t \in Range(Start)}, nextL |-> <<>>, err |-> None]
Step(a, e) ==
  IF e[2] \in a.seen THEN [a EXCEPT !.gen = @ + 1]
  ELSE [seen |-> a.seen \cup {e[2]}, gen |-> a.gen + 1, par |-> a.par \cup {<<e[2], e[1]>>},
        nextL |-> Append(a.nextL, e[2]), err |-> IF e[2] \in Bad THEN e[2] ELSE None]
RECURSIVE Fold(_, _)
Fold(es, a) == IF es = <<>> \/ a.err # None THEN a ELSE Fold(Tail(es), Step(a, Head(es)))
RECURSIVE Run(_, _)
Run(L, a) == LET r == Fold(Edges(L), [a EXCEPT !.nextL = <<>>]) IN
             IF r.err # None \/ r.nextL = <<>> THEN r ELSE Run(r.nextL, r)
Ref == Run(Start, Fresh)
RECURSIVE Path(_, _)
Path(par, t) == LET q == (CHOOSE x \in par : x[1] = t)[2] IN IF q = None THEN <<t>> ELSE Append(Path(par, q), t)
Report(a) == [verdict |-> IF a.err = None THEN "ok" ELSE "error", gen |-> a.gen, distinct |-> Cardinality(a.seen),
              trace |-> IF a.err = None THEN <<>> ELSE Path(a.par, a.err)]

VARIABLES L, nb,       \* the level, in order, and its number of batches
          next,        \* the atomic counter of batches
          cur, pos,    \* the batch a process is on, and the edge of it it is at
          out,         \* the edges it found in the batch, each with how: "made" (it claimed it), "seen", "starved"
          res, done,   \* the batches' results, and the batches done
          claim,       \* the claim table: each key "FREE", "CLAIMED", "SETTLED" or "FAILED"
          a,           \* the search's merge, as the one process's
          mb, me,      \* the batch and edge the merge is at
          phase,       \* "run", "ended", "error"
          alive, deaths, report

vars == <<L, nb, next, cur, pos, out, res, done, claim, a, mb, me, phase, alive, deaths, report>>

Init == /\ L = Start /\ nb = Batches(Start) /\ next = 1
        /\ cur = [p \in Procs |-> 0] /\ pos = [p \in Procs |-> 1] /\ out = [p \in Procs |-> <<>>]
        /\ res = [b \in 1..Batches(Start) |-> <<>>] /\ done = {} /\ claim = NoClaims
        /\ a = Fresh /\ mb = 1 /\ me = 1 /\ phase = "run" /\ alive = 1..NW /\ deaths = 0 /\ report = <<>>

Running(p) == p = 0 \/ p \in alive
Mine(p) == BatchEdges(L, cur[p])

\* A process takes the next batch: the counter is atomic.
Take(p) == /\ phase = "run" /\ Running(p) /\ cur[p] = 0 /\ next <= nb
           /\ cur' = [cur EXCEPT ![p] = next] /\ next' = next + 1
           /\ pos' = [pos EXCEPT ![p] = 1] /\ out' = [out EXCEPT ![p] = <<>>]
           /\ UNCHANGED <<L, nb, res, done, claim, a, mb, me, phase, alive, deaths, report>>

\* It takes the next edge of its batch. Its successor is seen as the level began, or claimed by CAS on its
\* key (the claim is the claimer's to settle), or the table is full and the search has it. A state
\* outside the layout is given back to the engine.
Find(p) == /\ phase = "run" /\ Running(p) /\ cur[p] # 0 /\ pos[p] <= Len(Mine(p))
           /\ LET e == Mine(p)[pos[p]] t == e[2] IN
              /\ pos' = [pos EXCEPT ![p] = @ + 1]
              /\ IF t \in Out
                 THEN out' = [out EXCEPT ![p] = Append(@, <<e[1], t, "engine">>)] /\ UNCHANGED claim
                 ELSE IF t \in a.seen \/ claim[t] # "FREE"
                 THEN out' = [out EXCEPT ![p] = Append(@, <<e[1], t, "seen">>)] /\ UNCHANGED claim
                 ELSE IF Cardinality({k \in DOMAIN Succ : claim[k] # "FREE"}) >= Cap
                 THEN out' = [out EXCEPT ![p] = Append(@, <<e[1], t, "starved">>)] /\ UNCHANGED claim
                 ELSE /\ claim' = [claim EXCEPT ![t] = "CLAIMED"]
                      /\ out' = [out EXCEPT ![p] = Append(@, <<e[1], t, "made">>)]
           /\ UNCHANGED <<L, nb, next, cur, res, done, a, mb, me, phase, alive, deaths, report>>

\* The claimer checks the invariants of the state and settles its claim.
Settle(p) == /\ phase = "run" /\ Running(p)
             /\ \E i \in 1..Len(out[p]) :
                  /\ out[p][i][3] = "made" /\ claim[out[p][i][2]] = "CLAIMED"
                  /\ claim' = [claim EXCEPT ![out[p][i][2]] = IF out[p][i][2] \in Bad THEN "FAILED" ELSE "SETTLED"]
             /\ UNCHANGED <<L, nb, next, cur, pos, out, res, done, a, mb, me, phase, alive, deaths, report>>

\* A state with a successor given back to the engine is the search's whole: its edges are taken again,
\* from its first, by the search, in place.
Keep(es, s) == LET Is(e) == e[1] = s IN SelectSeq(es, Is)
Given(es, s) == \E i \in 1..Len(es) : es[i][1] = s /\ es[i][3] = "engine"
Whole(es, b) == Concat([i \in 1..Len(Slice(L, b)) |->
                  LET s == Slice(L, b)[i] IN
                  IF Given(es, s) THEN (IF KeepsGivenBack THEN Keep(es, s) ELSE <<>>) \o Tag(Pairs(s, Succ[s]), "starved")
                  ELSE Keep(es, s)])

\* The batch is done once its edges are found and its claims settled: its results are the search's.
Publish(p) == /\ phase = "run" /\ Running(p) /\ cur[p] # 0 /\ pos[p] > Len(Mine(p))
              /\ \A i \in 1..Len(out[p]) : out[p][i][3] # "made" \/ claim[out[p][i][2]] # "CLAIMED"
              /\ res' = [res EXCEPT ![cur[p]] = Whole(out[p], cur[p])] /\ done' = done \cup {cur[p]}
              /\ cur' = [cur EXCEPT ![p] = 0]
              /\ UNCHANGED <<L, nb, next, pos, out, claim, a, mb, me, phase, alive, deaths, report>>

Settled(e) == e[3] # "seen" \/ e[2] \in a.seen \/ claim[e[2]] # "CLAIMED"
Lost == alive # 1..NW

\* The search merges the edges of the batches in order, as the one process takes them: the batch done,
\* the claim of a new successor settled. The first error ends the check at once.
Merge == /\ phase = "run" /\ mb <= nb /\ mb \in done /\ me <= Len(res[mb])
         /\ LET e == res[mb][me] IN
            /\ (e[3] = "starved" \/ Settled(e))
            /\ LET a2 == Step(a, <<e[1], e[2]>>) IN
               /\ a' = a2
               /\ IF a2.err # None THEN phase' = "ended" /\ report' = Report(a2) ELSE UNCHANGED <<phase, report>>
         /\ me' = me + 1
         /\ UNCHANGED <<L, nb, next, cur, pos, out, res, done, claim, mb, alive, deaths>>

NextBatch == /\ phase = "run" /\ mb <= nb /\ mb \in done /\ me > Len(res[mb])
             /\ mb' = mb + 1 /\ me' = 1
             /\ UNCHANGED <<L, nb, next, cur, pos, out, res, done, claim, a, phase, alive, deaths, report>>

\* All the level is merged: no new state ends the check; else the next level begins.
EndLevel == /\ phase = "run" /\ mb > nb
            /\ IF a.nextL = <<>>
               THEN /\ phase' = "ended" /\ report' = Report(a)
                    /\ UNCHANGED <<L, nb, next, cur, pos, out, res, done, claim, a, mb, me>>
               ELSE /\ L' = a.nextL /\ nb' = Batches(a.nextL)
                    /\ next' = 1 /\ mb' = 1 /\ me' = 1 /\ claim' = NoClaims
                    /\ cur' = [p \in Procs |-> 0] /\ out' = [p \in Procs |-> <<>>]
                    /\ a' = [a EXCEPT !.nextL = <<>>]
                    /\ done' = {}
                    /\ res' = [b \in 1..Batches(a.nextL) |-> <<>>]
                    /\ UNCHANGED <<pos, phase, report>>
            /\ UNCHANGED <<alive, deaths>>

Die(w) == /\ phase = "run" /\ w \in alive /\ deaths < MaxDeaths
          /\ alive' = alive \ {w} /\ deaths' = deaths + 1
          /\ UNCHANGED <<L, nb, next, cur, pos, out, res, done, claim, a, mb, me, phase, report>>

\* The search polls its workers where it waits, on a batch or on a claim, and ends the check with an error.
Blocked == /\ mb <= nb
           /\ \/ mb \notin done
              \/ /\ me <= Len(res[mb])
                 /\ ~(res[mb][me][3] = "starved" \/ Settled(res[mb][me]))
Poll == /\ phase = "run" /\ Lost /\ Blocked
        /\ phase' = "error"
        /\ UNCHANGED <<L, nb, next, cur, pos, out, res, done, claim, a, mb, me, alive, deaths, report>>

Ended == phase \in {"ended", "error"}

Next == \/ \E p \in Procs : Take(p) \/ Find(p) \/ Settle(p) \/ Publish(p)
        \/ \E w \in 1..NW : Die(w)
        \/ Merge \/ NextBatch \/ EndLevel \/ Poll
        \/ (Ended /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Merge) /\ WF_vars(NextBatch) /\ WF_vars(EndLevel) /\ WF_vars(Poll)
        /\ \A p \in Procs : WF_vars(Take(p)) /\ WF_vars(Find(p)) /\ WF_vars(Settle(p)) /\ WF_vars(Publish(p))

(* Guarantees *)

\* However many workers, a full table, or states given back to the engine: the report is the one process's.
Same == (phase = "ended") => report = Report(Ref)

\* No batch is taken twice, and the table holds each state once, never past its room.
Once == /\ \A p, q \in Procs : (p # q /\ cur[p] # 0) => cur[p] # cur[q]
        /\ Cardinality({k \in DOMAIN Succ : claim[k] # "FREE"}) <= Cap
        /\ \A b \in done : b \in 1..nb

\* An error is reported as a shortest trace, and not an ok.
Shortest == (phase = "ended" /\ report.verdict = "error") =>
              /\ report.trace[1] \in Range(Start) /\ report.trace[Len(report.trace)] \in Bad
              /\ \A i \in 1..(Len(report.trace) - 1) : report.trace[i + 1] \in Range(Succ[report.trace[i]])

\* A check ends: with its report, or an error for a worker lost.
Ends == <>Ended

\* Reachable: an ok, an error.
NeverOk == ~(phase = "ended" /\ report.verdict = "ok")

====
