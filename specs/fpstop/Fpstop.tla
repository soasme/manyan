---- MODULE Fpstop ----
(***************************************************************************)
(* -metadir -fpstop: every fingerprint stays in memory, in a set of room   *)
(* for Cap of them. A state that would not fit stops the check: the counts *)
(* so far, exit status 123, no verdict; the checkpoint written just before *)
(* the set filled is kept (with workers, an older one, or none). The      *)
(* check can be recovered with -recover, with more room (or the same, or   *)
(* less), any number of times; with room for all the states, it ends with  *)
(* the verdict and the counts of a check that never stopped.               *)
(*                                                                         *)
(* A check takes the edges of the graph one at a time: an initial state is *)
(* the edge from 0. An edge to a state not seen takes a slot, or stops.    *)
(* The faults of #1677 and #1678 are flags that hunt them.                 *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Initial, Succ, Bad, Caps, MaxResumes,
          CountsAfterFill,   \* #1677: -recover restores its counters after it fills the set
          NoRoomSpins        \* #1678: a set with no slot never stops

Out(t) == {<<t, u>> : u \in Succ[t]}
Start == {<<0, t>> : t \in Initial}

\* The graph of the configs: 1 to 2 and 3, both to 4, 3 to 5 too, 4 back to 1, 5 to itself.
Grid == <<{2, 3}, {4}, {4, 5}, {1}, {5}>>

RECURSIVE Reach(_)
Reach(S) == LET T == S \cup UNION {Succ[t] : t \in S} IN IF T = S THEN S ELSE Reach(T)
Reached == Reach(Initial)
Total == Cardinality(Start) + Cardinality(UNION {Out(t) : t \in Reached})

VARIABLES seen,       \* the fingerprints in the set
          todo,       \* the edges not taken yet
          generated,  \* the edges taken
          cap,        \* the room of the set
          phase,      \* "run", "stopped" (exit 123), "ok" or "violated"
          ckpt,       \* the checkpoint kept at a stop: what the check had
          reported,   \* the counts printed at the last stop
          resumes

vars == <<seen, todo, generated, cap, phase, ckpt, reported, resumes>>

NoCkpt == [has |-> FALSE, seen |-> {}, todo |-> {}, generated |-> 0]

Init == /\ cap \in Caps
         /\ seen = {} /\ todo = Start /\ generated = 0 /\ phase = "run"
         /\ ckpt = NoCkpt /\ reported = <<0, 0>> /\ resumes = 0

\* An edge to a state in the set is counted; one to a new state takes a slot,
\* or, with none left, stops the check before it is counted.
Take == /\ phase = "run" /\ todo # {} /\ ~(NoRoomSpins /\ cap = 0)
        /\ \E ed \in todo :
             LET t == ed[2] IN
             /\ IF t \in seen
                THEN /\ todo' = todo \ {ed} /\ generated' = generated + 1
                     /\ UNCHANGED <<seen, phase, ckpt, reported>>
                ELSE IF Cardinality(seen) >= cap
                THEN /\ phase' = "stopped"
                     /\ reported' = <<generated, Cardinality(seen)>>
                     /\ UNCHANGED <<seen, todo, generated, ckpt>>
                ELSE /\ seen' = seen \cup {t}
                     /\ todo' = (todo \ {ed}) \cup Out(t)
                     /\ generated' = generated + 1
                     /\ phase' = IF t \in Bad THEN "violated" ELSE phase
                     \* a checkpoint is written just before the set fills
                     /\ ckpt' = IF Cardinality(seen) + 1 = cap
                                THEN [has |-> TRUE, seen |-> seen', todo |-> todo', generated |-> generated']
                                ELSE ckpt
                     /\ UNCHANGED reported
        /\ UNCHANGED <<cap, resumes>>

Finish == /\ phase = "run" /\ todo = {}
          /\ phase' = "ok"
          /\ UNCHANGED <<seen, todo, generated, cap, ckpt, reported, resumes>>

\* -recover, with any room: it fills the set from the checkpoint, and stops if
\* that does not fit, with the counts the checkpoint has.
Resume == /\ phase = "stopped" /\ ckpt.has /\ resumes < MaxResumes
          /\ \E c \in Caps :
               /\ cap' = c /\ resumes' = resumes + 1
               /\ IF Cardinality(ckpt.seen) > c
                  THEN /\ phase' = "stopped"
                       /\ reported' = IF CountsAfterFill THEN <<0, c>> ELSE <<ckpt.generated, Cardinality(ckpt.seen)>>
                       /\ UNCHANGED <<seen, todo, generated, ckpt>>
                  ELSE /\ phase' = "run" /\ seen' = ckpt.seen /\ todo' = ckpt.todo /\ generated' = ckpt.generated
                       /\ UNCHANGED <<ckpt, reported>>

\* A set with no slot spins, taking nothing.
Spin == NoRoomSpins /\ phase = "run" /\ cap = 0 /\ UNCHANGED vars

Ended == phase \in {"ok", "violated"} \/ (phase = "stopped" /\ (resumes = MaxResumes \/ ~ckpt.has))

Next == Take \/ Finish \/ Resume \/ Spin \/ (Ended /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Take) /\ WF_vars(Finish) /\ WF_vars(Resume)

(* Guarantees *)

\* A verdict is the one of a check that never stopped, counts included.
Verdict == /\ phase = "ok" => (seen = Reached /\ generated = Total /\ Reached \cap Bad = {})
           /\ phase = "violated" => (Reached \cap Bad # {} /\ seen \subseteq Reached)

\* A stop prints the counts so far, never fewer than the checkpoint kept had;
\* the set never holds more than its room.
Stop == phase = "stopped" =>
          /\ reported[1] >= ckpt.generated /\ reported[2] >= Cardinality(ckpt.seen)
Room == Cardinality(seen) <= cap \/ phase = "stopped"

\* However little room, the check ends (stopped, until recovered with more).
Ends == <>(phase # "run")

\* The verdict is reachable: the guarantees above are not for a check that never ends in one.
NeverOk == phase # "ok"

====
