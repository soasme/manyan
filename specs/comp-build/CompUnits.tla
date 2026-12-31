---- MODULE CompUnits ----
(***************************************************************************)
(* -jit's code built in units, several in flight, kept in a cache of what  *)
(* cc built, and loaded while the check runs (CompBuild is the one build   *)
(* of a process's checks; this is its units, and what the search does as   *)
(* they load). A unit is a group of actions, here one action. The search   *)
(* expands a state action by action. An action whose code is not loaded is *)
(* the engine's; one whose code is loaded runs its code, with the engine's *)
(* successors (a lowered action that gives a state up leaves it to the     *)
(* engine, which is the same step here). A unit is asked for when the      *)
(* check has run 0.2 s, in any order, may not be made (out of memory), is  *)
(* built by cc, which finishes at any moment, and is loaded between two    *)
(* actions. A check's units are abandoned as the next starts and at the    *)
(* process's exit.                                                         *)
(*                                                                          *)
(* The cache holds the text of each unit cc built and loaded, by a hash of *)
(* it, also from the processes before. A unit whose text is there is       *)
(* loaded without cc as soon as it is asked for: the text must be the same *)
(* byte for byte, not only its hash.                                       *)
(*                                                                          *)
(* Guarantees: the code a check runs is its own model's, built or cached;  *)
(* the switch from the engine to code loses and repeats no action of any   *)
(* state, so the check ends with the states the engine alone finds; at     *)
(* exit no cc runs.                                                        *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Checks,    \* the checks the process runs, one after another
          Units,     \* the actions, each a unit
          Top,       \* the states are 0 .. Top, 0 the initial one
          Model,     \* the model each check is of: a number, equal for equal texts
          Collide,   \* all units have one hash (a hunt), not a hash for each model
          Abandon,   \* a check's units abandoned as the next starts, and at exit: TRUE, as built
          Compare,   \* a cached text used when the same byte for byte, not its hash alone: TRUE, as built
          Switch     \* what loading code does to the state being expanded: "keep" (as built), "restart", "drop"

VARIABLES check,     \* the check running, or the last one, 0 before the first
          running,   \* whether it is running
          asked,     \* the units asked for
          cache,     \* the units built: pairs of the model whose text it is and the unit
          build,     \* each unit's build: the model it is the text of, 0 none
          done,      \* the units cc is done with
          loaded,    \* each unit's code the search runs: the model it is the text of, 0 none
          seen,      \* the states found
          todo,      \* found, not yet being expanded
          cur,       \* the state being expanded, -1 none
          left,      \* its actions not yet run
          applied,   \* how many times each action ran from each state, up to 2
          result,    \* the states a check ended with, of the last
          exited     \* the process has ended
vars == <<check, running, asked, cache, build, done, loaded, seen, todo, cur, left, applied, result, exited>>

States == 0 .. Top
\* The checks' models for the configs: the first and the last of one model, the one between of another.
OneTwoOne == <<1, 2, 1>>

Models == {Model[c] : c \in 1 .. Checks}
Succ(a, s) == IF s + a <= Top THEN {s + a} ELSE {}

\* What the engine alone finds.
Reach == LET R[k \in 0 .. Top] == IF k = 0 THEN {0} ELSE R[k - 1] \cup {t \in States : \E s \in R[k - 1], a \in Units : t \in Succ(a, s)}
         IN R[Top]

Init == /\ cache \in SUBSET (Models \X Units)   \* what the processes before built
        /\ check = 0 /\ running = FALSE /\ asked = {} /\ build = [a \in Units |-> 0] /\ done = {}
        /\ loaded = [a \in Units |-> 0] /\ seen = {} /\ todo = {} /\ cur = -1 /\ left = {}
        /\ applied = [p \in States \X Units |-> 0] /\ result = {} /\ exited = FALSE

Start == /\ ~running /\ check < Checks
         /\ check' = check + 1 /\ running' = TRUE /\ asked' = {} /\ loaded' = [a \in Units |-> 0]
         /\ seen' = {0} /\ todo' = {0} /\ cur' = -1 /\ left' = {}
         /\ applied' = [p \in States \X Units |-> 0]
         /\ IF Abandon THEN build' = [a \in Units |-> 0] /\ done' = {} ELSE UNCHANGED <<build, done>>
         /\ UNCHANGED <<cache, result, exited>>

HashOf(m) == IF Collide THEN 0 ELSE m

\* The cached text a unit is looked for by: of the model, or of any whose hash is its.
Cached(m, a) == {e \in cache : e[2] = a /\ IF Compare THEN e[1] = m ELSE HashOf(e[1]) = HashOf(m)}

\* The unit of a made, in place of what was there: from the cache, done at once, or by cc, which is not yet done;
\* or not made, nothing changed.
Ask(a) == /\ running /\ a \notin asked /\ asked' = asked \cup {a}
          /\ \/ /\ Cached(Model[check], a) # {}
                /\ \E e \in Cached(Model[check], a) : build' = [build EXCEPT ![a] = e[1]]
                /\ done' = done \cup {a}
             \/ /\ Cached(Model[check], a) = {}
                /\ build' = [build EXCEPT ![a] = Model[check]] /\ done' = done \ {a}
             \/ UNCHANGED <<build, done>>
          /\ UNCHANGED <<cache, check, running, loaded, seen, todo, cur, left, applied, result, exited>>

Finish(a) == /\ build[a] # 0 /\ a \notin done /\ done' = done \cup {a}
             /\ UNCHANGED <<cache, check, running, asked, build, loaded, seen, todo, cur, left, applied, result, exited>>

\* What is done is loaded, the build gone, and kept in the cache; between two actions, with a state half expanded.
Load(a) == /\ running /\ a \in asked /\ build[a] # 0 /\ a \in done
           /\ loaded' = [loaded EXCEPT ![a] = build[a]] /\ build' = [build EXCEPT ![a] = 0] /\ done' = done \ {a}
           /\ cache' = cache \cup {<<build[a], a>>}
           /\ CASE Switch = "keep" -> UNCHANGED <<todo, cur, left, applied, seen>>
                [] Switch = "restart" ->   \* the state's expansion again from its first action
                     /\ IF cur >= 0 THEN todo' = todo \cup {cur} /\ cur' = -1 /\ left' = {} ELSE UNCHANGED <<todo, cur, left>>
                     /\ UNCHANGED <<applied, seen>>
                [] Switch = "drop" ->      \* the state's actions still to run are not
                     /\ IF cur >= 0 THEN left' = {} ELSE UNCHANGED left
                     /\ UNCHANGED <<todo, cur, applied, seen>>
           /\ UNCHANGED <<check, running, asked, result, exited>>

Pick == /\ running /\ cur = -1 /\ todo # {}
        /\ \E s \in todo : cur' = s /\ todo' = todo \ {s}
        /\ left' = Units
        /\ UNCHANGED <<cache, check, running, asked, build, done, loaded, seen, applied, result, exited>>

\* Action a of the state, the code's if loaded, else the engine's: the same successors.
Run(a) == /\ cur >= 0 /\ a \in left
          /\ seen' = seen \cup Succ(a, cur) /\ todo' = todo \cup (Succ(a, cur) \ seen)
          /\ left' = left \ {a}
          /\ applied' = [applied EXCEPT ![<<cur, a>>] = IF @ < 2 THEN @ + 1 ELSE @]
          /\ UNCHANGED <<cache, check, running, asked, build, done, loaded, cur, result, exited>>

Next_ == /\ cur >= 0 /\ left = {} /\ cur' = -1
         /\ UNCHANGED <<cache, check, running, asked, build, done, loaded, seen, todo, left, applied, result, exited>>

End == /\ running /\ cur = -1 /\ todo = {} /\ running' = FALSE /\ loaded' = [a \in Units |-> 0] /\ result' = seen
       /\ UNCHANGED <<cache, check, asked, build, done, seen, todo, cur, left, applied, exited>>

\* The process ends: what is built is stopped (atexit).
Exit == /\ ~running /\ check = Checks /\ ~exited /\ exited' = TRUE
        /\ IF Abandon THEN build' = [a \in Units |-> 0] /\ done' = {} ELSE UNCHANGED <<build, done>>
        /\ UNCHANGED <<cache, check, running, asked, loaded, seen, todo, cur, left, applied, result>>

Next == Start \/ (\E a \in Units : Ask(a) \/ Finish(a) \/ Load(a) \/ Run(a)) \/ Pick \/ Next_ \/ End \/ Exit
Spec == Init /\ [][Next]_vars

\* The code run is the running check's own model's.
OwnCode == \A a \in Units : loaded[a] # 0 => running /\ loaded[a] = Model[check]
\* No action of a state is run twice.
Once == \A p \in States \X Units : applied[p] <= 1
\* A state expanded has had each of its actions run.
Whole == \A s \in States : (s \in seen \ todo /\ s # cur) => \A a \in Units : applied[<<s, a>>] = 1
\* The check ends with what the engine alone finds.
Same == ~running /\ check > 0 => result = Reach
\* No cc is left running at the process's exit.
NoneLeft == exited => \A a \in Units : build[a] = 0
TypeOK == /\ check \in 0 .. Checks /\ build \in [Units -> 0 .. Checks] /\ loaded \in [Units -> 0 .. Checks]
          /\ cache \subseteq Models \X Units /\ done \subseteq Units
          /\ seen \subseteq States /\ todo \subseteq States /\ cur \in -1 .. Top /\ left \subseteq Units
          /\ applied \in [States \X Units -> 0 .. 2]
====
