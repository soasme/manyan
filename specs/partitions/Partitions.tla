---- MODULE Partitions ----
(***************************************************************************)
(* -coordinator PORT -partitions N, and N workers that -join: the search   *)
(* by levels, each state kept by the worker that owns its fingerprint.     *)
(*                                                                         *)
(* The coordinator waits for N workers to join (one may leave, refusing    *)
(* the model, and another is waited for; if every worker that joined has   *)
(* refused, and none has joined within 60 s of the last refusal, it exits  *)
(* with an error, printing each reason), then keeps the initial states     *)
(* with their owners. In a level each worker expands its states and sends  *)
(* each successor to its owner; messages arrive in any order. The owner    *)
(* keeps the first of a state, or, with SYMMETRY, of its class: the one    *)
(* found from the parent of least fingerprint. When all workers have       *)
(* expanded and every message is in, the level ends: an error in the new   *)
(* states is reported with its trace; no new state ends the check; else    *)
(* the next level starts. A worker lost ends the check (exit 255).         *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, Sequences, TLC

CONSTANTS NP, Initial, Succ, Bad, Class, Fp, Symmetry, MaxRefusals, MaxLost,
          GivesUp,              \* the coordinator exits when every worker has refused (before #1676 it waited)
          JoinersAlwaysRefuse   \* #1676: every joiner refuses what it is sent

\* The graph of the configs: 1 to 2 and 3, which lead to 4 and 6, both to 5. States 4 and 6 are
\* one class under SYMMETRY. Fingerprints (Fp) are of the classes; 2 and 3 are the parents of
\* that class, the one of least fingerprint, 3, the one it is found from.
Graph == (1 :> {2, 3} @@ 2 :> {4} @@ 3 :> {6} @@ 4 :> {5} @@ 5 :> {5} @@ 6 :> {5})
Folded == [n \in 1..6 |-> IF n = 6 THEN 4 ELSE n]
Alone == [n \in 1..6 |-> n]
Prints == <<10, 7, 4, 3, 6, 9>>

Workers == 1..NP
Owner(s) == (Fp[Class[s]] % NP) + 1
\* The steps from the states S, as pairs of a state and its successor.
Pairs(S) == UNION {{<<s, t>> : t \in Succ[s]} : s \in S}

\* The search on one machine: the classes reached, the successors of one
\* state of each, and the levels.
RECURSIVE Reach(_)
Reach(S) == LET T == S \cup {Class[t] : t \in UNION {Succ[r] : r \in S}} IN IF T = S THEN S ELSE Reach(T)
Reached == Reach({Class[i] : i \in Initial})
Rep(c) == CHOOSE s \in DOMAIN Succ : Class[s] = c   \* a state of the class: equal degrees by symmetry
RefGenerated == Cardinality(Initial) + Cardinality(Pairs({Rep(c) : c \in Reached}))

VARIABLES phase,     \* "join", "level", "ok", "violated", "lost", "refused"
          joined, refusals, lost,
          lvl,       \* the level being expanded
          cur,       \* each worker's states to expand
          next,      \* the states each owner found for the next level, with the parent
          seen,      \* each worker's classes
          expanded,  \* the workers that have sent this level's successors
          msgs,      \* the successors in flight, to each owner, with the parent
          hist,      \* what the owners keep of earlier levels: each state, with its parent
          gen,       \* the states generated
          reported   \* the check's report: counts, depth and error

vars == <<phase, joined, refusals, lost, lvl, cur, next, seen, expanded, msgs, hist, gen, reported>>

Empty == [w \in Workers |-> {}]

Init == /\ phase = "join" /\ joined = {} /\ refusals = 0 /\ lost = {}
        /\ lvl = 0 /\ cur = Empty /\ next = Empty /\ seen = Empty /\ expanded = {}
        /\ msgs = Empty /\ hist = {} /\ gen = 0 /\ reported = <<>>

\* A worker joins, or refuses and leaves (a new one may take its place: at most MaxRefusals come).
Join == /\ phase = "join"
        /\ \E w \in Workers \ joined :
             \/ /\ ~JoinersAlwaysRefuse
                /\ joined' = joined \cup {w}
                /\ UNCHANGED refusals
             \/ /\ refusals < MaxRefusals
                /\ refusals' = refusals + 1
                /\ UNCHANGED joined
        /\ UNCHANGED <<phase, lost, lvl, cur, next, seen, expanded, msgs, hist, gen, reported>>

\* The coordinator, with no worker to wait on, waits.
Waiting == phase = "join" /\ UNCHANGED vars

\* Every worker that joined has refused, and none joined for 60 s: the coordinator
\* exits with an error, with the reason of each refusal.
GiveUp == /\ GivesUp /\ phase = "join" /\ joined = {} /\ refusals > 0
          /\ phase' = "refused" /\ reported' = refusals
          /\ UNCHANGED <<joined, refusals, lost, lvl, cur, next, seen, expanded, msgs, hist, gen>>

\* With its workers, the coordinator starts: each initial state goes to its owner.
Start == /\ phase = "join" /\ joined = Workers
         /\ phase' = "level"
         /\ cur' = [w \in Workers |-> {s \in Initial : Owner(s) = w}]
         /\ seen' = [w \in Workers |-> {Class[s] : s \in {i \in Initial : Owner(i) = w}}]
         /\ gen' = Cardinality(Initial)
         /\ UNCHANGED <<joined, refusals, lost, lvl, next, expanded, msgs, hist, reported>>

Expand(w) == /\ phase = "level" /\ w \notin lost /\ w \notin expanded
             /\ msgs' = [o \in Workers |-> msgs[o] \cup {m \in Pairs(cur[w]) : Owner(m[2]) = o}]
             /\ gen' = gen + Cardinality(Pairs(cur[w]))
             /\ expanded' = expanded \cup {w}
             /\ UNCHANGED <<phase, joined, refusals, lost, lvl, cur, next, seen, hist, reported>>

\* An owner takes a successor: the first of its class stays; with SYMMETRY, one from a
\* parent of lesser fingerprint replaces it.
Deliver(w) == /\ phase = "level" /\ w \notin lost
              /\ \E m \in msgs[w] :
                   LET p == m[1] t == m[2] c == Class[t]
                       old == {n \in next[w] : Class[n[2]] = c} IN
                   /\ msgs' = [msgs EXCEPT ![w] = @ \ {m}]
                   /\ IF c \in seen[w]
                      THEN IF Symmetry /\ old # {} /\ \A n \in old : Fp[p] < Fp[n[1]]
                           THEN next' = [next EXCEPT ![w] = (@ \ old) \cup {<<p, t>>}]
                           ELSE next' = next
                      ELSE next' = [next EXCEPT ![w] = @ \cup {<<p, t>>}]
                   /\ seen' = [seen EXCEPT ![w] = @ \cup {c}]
              /\ UNCHANGED <<phase, joined, refusals, lost, lvl, cur, expanded, hist, gen, reported>>

\* The behavior to a state, by the parents the owners keep.
RECURSIVE Trace(_, _)
Trace(t, H) == IF t \in Initial THEN <<t>>
               ELSE LET n == CHOOSE n \in H : Class[n[2]] = Class[t] IN Append(Trace(n[1], H), t)

Settled == /\ phase = "level" /\ expanded = Workers \ lost /\ \A w \in Workers : msgs[w] = {}
NewStates == UNION {next[w] : w \in Workers}

\* The level ends. An error is reported with its trace; no new state ends the check; else the next level.
EndLevel == /\ Settled /\ lost = {}
            /\ hist' = hist \cup NewStates
            /\ IF \E n \in NewStates : n[2] \in Bad
               THEN /\ phase' = "violated"
                    /\ reported' = <<gen, Trace((CHOOSE n \in NewStates : n[2] \in Bad)[2], hist \cup NewStates)>>
                    /\ UNCHANGED <<lvl, cur, next, expanded>>
               ELSE IF NewStates = {}
               THEN /\ phase' = "ok" /\ reported' = <<gen, <<>>>> /\ UNCHANGED <<lvl, cur, next, expanded>>
               ELSE /\ lvl' = lvl + 1
                    /\ cur' = [w \in Workers |-> {n[2] : n \in next[w]}]
                    /\ next' = Empty /\ expanded' = {}
                    /\ UNCHANGED <<phase, reported>>
            /\ UNCHANGED <<joined, refusals, lost, seen, msgs, gen>>

\* A worker is lost, and the coordinator ends the check.
Lose(w) == /\ phase \in {"join", "level"} /\ w \in joined /\ lost = {} /\ Cardinality(lost) < MaxLost
           /\ lost' = lost \cup {w}
           /\ UNCHANGED <<phase, joined, refusals, lvl, cur, next, seen, expanded, msgs, hist, gen, reported>>
Notice == /\ phase \in {"join", "level"} /\ lost # {}
          /\ phase' = "lost"
          /\ UNCHANGED <<joined, refusals, lost, lvl, cur, next, seen, expanded, msgs, hist, gen, reported>>

Ended == phase \in {"ok", "violated", "lost", "refused"}

Next == \/ Join \/ Waiting \/ Start \/ EndLevel \/ Notice \/ GiveUp
        \/ \E w \in Workers : Expand(w) \/ Deliver(w) \/ Lose(w)
        \/ (Ended /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Join) /\ WF_vars(Start) /\ WF_vars(EndLevel) /\ WF_vars(Notice) /\ WF_vars(GiveUp)
        /\ \A w \in Workers : WF_vars(Expand(w)) /\ WF_vars(Deliver(w))

(* Guarantees *)

\* A check that completes has the counts of one machine.
Same == phase = "ok" =>
          /\ gen = RefGenerated
          /\ UNION {seen[w] : w \in Workers} = Reached

\* Each class is kept by its owner alone.
Partitioned == \A w \in Workers : \A c \in seen[w] : (Fp[c] % NP) + 1 = w

\* An error is reported with a behavior of the nearest one's length.
RECURSIVE Within(_)
Within(k) == IF k = 0 THEN {Class[i] : i \in Initial}
             ELSE Within(k - 1) \cup {Class[t] : t \in UNION {Succ[s] : s \in Within(k - 1)}}
Nearest == CHOOSE k \in 0..Cardinality(DOMAIN Succ) : Within(k) \cap {Class[b] : b \in Bad} # {}
                                                   /\ \A j \in 0..(k - 1) : Within(j) \cap {Class[b] : b \in Bad} = {}
Behavior == phase = "violated" =>
              LET tr == reported[2] IN
              /\ Len(tr) = Nearest + 1 /\ tr[1] \in Initial /\ tr[Len(tr)] \in Bad
              /\ \A i \in 1..(Len(tr) - 1) : tr[i + 1] \in Succ[tr[i]]

\* With SYMMETRY, once a level is in, each class of it was found from the least parent,
\* whatever the order of the messages.
Least == (Symmetry /\ Settled /\ lost = {}) =>
           \A w \in Workers : \A n \in next[w] :
             \A m \in Pairs(UNION {cur[o] : o \in Workers}) :
               Class[m[2]] = Class[n[2]] => Fp[n[1]] <= Fp[m[1]]

\* However the workers are lost or refuse, the check ends; a check where every worker
\* refuses ends with an error, which names each refusal, and never while one works.
Ends == <>Ended
Refused == phase = "refused" => (joined = {} /\ reported = refusals /\ refusals > 0)
EveryRefuses == JoinersAlwaysRefuse => <>(phase = "refused")

\* Reachable: the guarantees are not for a check that never completes.
NeverOk == phase # "ok"

====
