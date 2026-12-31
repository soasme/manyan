---- MODULE CompUnits ----
(***************************************************************************)
(* -jit's code built one unit for each action, several in flight, and      *)
(* loaded while the check runs (CompBuild is the one build of a process's  *)
(* checks; this is its units, and what the search does as they load).     *)
(* The search expands a state action by action. An action whose code is    *)
(* not loaded is the engine's; one whose code is loaded runs its code, with *)
(* the engine's successors (a lowered action that gives a state up leaves *)
(* it to the engine, which is the same step here). A unit is asked for     *)
(* when the check has run 0.2 s, in any order (the hottest first, as       *)
(* built), may not be made (out of memory), is built by cc, which          *)
(* finishes at any moment, and is loaded between two actions. A check's    *)
(* units are abandoned as the next starts and at the process's exit.       *)
(*                                                                          *)
(* Guarantees: the code a check runs is its own model's; the switch from   *)
(* the engine to code loses and repeats no action of any state, so the     *)
(* check ends with the states the engine alone finds; at exit no cc runs.  *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Checks,    \* the checks the process runs, one after another
          Units,     \* the actions, each a unit
          Top,       \* the states are 0 .. Top, 0 the initial one
          Abandon,   \* a check's units abandoned as the next starts, and at exit: TRUE, as built
          Switch     \* what loading code does to the state being expanded: "keep" (as built), "restart", "drop"

VARIABLES check,     \* the check running, or the last one, 0 before the first
          running,   \* whether it is running
          asked,     \* the units asked for
          build,     \* each unit's build: the check it is for, 0 none
          done,      \* the units cc is done with
          loaded,    \* each unit's code the search runs: the check it is of, 0 none
          seen,      \* the states found
          todo,      \* found, not yet being expanded
          cur,       \* the state being expanded, -1 none
          left,      \* its actions not yet run
          applied,   \* how many times each action ran from each state, up to 2
          result,    \* the states a check ended with, of the last
          exited     \* the process has ended
vars == <<check, running, asked, build, done, loaded, seen, todo, cur, left, applied, result, exited>>

States == 0 .. Top
Succ(a, s) == IF s + a <= Top THEN {s + a} ELSE {}

\* What the engine alone finds.
Reach == LET R[k \in 0 .. Top] == IF k = 0 THEN {0} ELSE R[k - 1] \cup {t \in States : \E s \in R[k - 1], a \in Units : t \in Succ(a, s)}
         IN R[Top]

Init == /\ check = 0 /\ running = FALSE /\ asked = {} /\ build = [a \in Units |-> 0] /\ done = {}
        /\ loaded = [a \in Units |-> 0] /\ seen = {} /\ todo = {} /\ cur = -1 /\ left = {}
        /\ applied = [p \in States \X Units |-> 0] /\ result = {} /\ exited = FALSE

Start == /\ ~running /\ check < Checks
         /\ check' = check + 1 /\ running' = TRUE /\ asked' = {} /\ loaded' = [a \in Units |-> 0]
         /\ seen' = {0} /\ todo' = {0} /\ cur' = -1 /\ left' = {}
         /\ applied' = [p \in States \X Units |-> 0]
         /\ IF Abandon THEN build' = [a \in Units |-> 0] /\ done' = {} ELSE UNCHANGED <<build, done>>
         /\ UNCHANGED <<result, exited>>

\* The unit of a made, a build of its own in place of what was there; or not made, nothing changed.
Ask(a) == /\ running /\ a \notin asked /\ asked' = asked \cup {a}
          /\ \/ build' = [build EXCEPT ![a] = check] /\ done' = done \ {a}
             \/ UNCHANGED <<build, done>>
          /\ UNCHANGED <<check, running, loaded, seen, todo, cur, left, applied, result, exited>>

Finish(a) == /\ build[a] # 0 /\ a \notin done /\ done' = done \cup {a}
             /\ UNCHANGED <<check, running, asked, build, loaded, seen, todo, cur, left, applied, result, exited>>

\* What is done is loaded, the build gone; between two actions, with a state half expanded.
Load(a) == /\ running /\ a \in asked /\ build[a] # 0 /\ a \in done
           /\ loaded' = [loaded EXCEPT ![a] = build[a]] /\ build' = [build EXCEPT ![a] = 0] /\ done' = done \ {a}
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
        /\ UNCHANGED <<check, running, asked, build, done, loaded, seen, applied, result, exited>>

\* Action a of the state, the code's if loaded, else the engine's: the same successors.
Run(a) == /\ cur >= 0 /\ a \in left
          /\ \/ loaded[a] = check
             \/ loaded[a] = 0
          /\ seen' = seen \cup Succ(a, cur) /\ todo' = todo \cup (Succ(a, cur) \ seen)
          /\ left' = left \ {a}
          /\ applied' = [applied EXCEPT ![<<cur, a>>] = IF @ < 2 THEN @ + 1 ELSE @]
          /\ UNCHANGED <<check, running, asked, build, done, loaded, cur, result, exited>>

Next_ == /\ cur >= 0 /\ left = {} /\ cur' = -1
         /\ UNCHANGED <<check, running, asked, build, done, loaded, seen, todo, left, applied, result, exited>>

End == /\ running /\ cur = -1 /\ todo = {} /\ running' = FALSE /\ loaded' = [a \in Units |-> 0] /\ result' = seen
       /\ UNCHANGED <<check, asked, build, done, seen, todo, cur, left, applied, exited>>

\* The process ends: what is built is stopped (atexit).
Exit == /\ ~running /\ check = Checks /\ ~exited /\ exited' = TRUE
        /\ IF Abandon THEN build' = [a \in Units |-> 0] /\ done' = {} ELSE UNCHANGED <<build, done>>
        /\ UNCHANGED <<check, running, asked, loaded, seen, todo, cur, left, applied, result>>

Next == Start \/ (\E a \in Units : Ask(a) \/ Finish(a) \/ Load(a) \/ Run(a)) \/ Pick \/ Next_ \/ End \/ Exit
Spec == Init /\ [][Next]_vars

\* The code run is the running check's own.
OwnCode == \A a \in Units : loaded[a] # 0 => running /\ loaded[a] = check
\* No action of a state is run twice.
Once == \A p \in States \X Units : applied[p] <= 1
\* A state expanded has had each of its actions run.
Whole == \A s \in States : (s \in seen \ todo /\ s # cur) => \A a \in Units : applied[<<s, a>>] = 1
\* The check ends with what the engine alone finds.
Same == ~running /\ check > 0 => result = Reach
\* No cc is left running at the process's exit.
NoneLeft == exited => \A a \in Units : build[a] = 0
TypeOK == /\ check \in 0 .. Checks /\ build \in [Units -> 0 .. Checks] /\ loaded \in [Units -> 0 .. Checks]
          /\ seen \subseteq States /\ todo \subseteq States /\ cur \in -1 .. Top /\ left \subseteq Units
          /\ applied \in [States \X Units -> 0 .. 2]
====
