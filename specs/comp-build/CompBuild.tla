---- MODULE CompBuild ----
(***************************************************************************)
(* -comp's background build, across the checks of one process (a           *)
(* libmanyan caller, or test-again). A check that has run 0.2 s asks for   *)
(* its model's code once (ly_compile): a unit, which may fail to be made   *)
(* (out of memory: no build), then cc on it, which may finish at any       *)
(* moment, also after the check has ended. Once it has asked, the search   *)
(* loads a build that is done and runs its code. When a check starts,      *)
(* reset_check abandons a build that is still there (Abandon, as built);   *)
(* before bbad5e26f only the process's exit did.                           *)
(*                                                                          *)
(* Guarantees: the code a check runs was built for that check's model;     *)
(* and no build is dropped while cc still runs on it.                      *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Checks,    \* the checks the process runs, one after another
          Abandon    \* reset_check abandons the build of the check before: TRUE, as built

VARIABLES check,     \* the check running, or the last one, 0 before the first
          running,   \* whether it is running
          asked,     \* whether it has asked for its code (ly_compiled)
          build,     \* the build there is: the check it is for, 0 none
          done,      \* whether cc is done with it
          loaded,    \* the check whose code the search runs, 0 none
          dropped    \* builds let go of while cc ran on them
vars == <<check, running, asked, build, done, loaded, dropped>>

Init == check = 0 /\ running = FALSE /\ asked = FALSE /\ build = 0 /\ done = FALSE /\ loaded = 0 /\ dropped = 0

Start == /\ ~running /\ check < Checks
         /\ check' = check + 1 /\ running' = TRUE /\ asked' = FALSE /\ loaded' = 0
         /\ IF Abandon THEN build' = 0 /\ done' = FALSE ELSE UNCHANGED <<build, done>>
         /\ UNCHANGED dropped

\* ly_compile: its unit made, a build of its own in place of what was there; or not made, nothing changed.
Ask == /\ running /\ ~asked /\ asked' = TRUE
       /\ \/ /\ build' = check /\ done' = FALSE
             /\ dropped' = dropped + (IF build # 0 /\ ~done THEN 1 ELSE 0)
          \/ UNCHANGED <<build, done, dropped>>
       /\ UNCHANGED <<check, running, loaded>>

Finish == /\ build # 0 /\ ~done /\ done' = TRUE
          /\ UNCHANGED <<check, running, asked, build, loaded, dropped>>

\* Every 1024 states once it has asked: what is done is loaded, and the build is gone.
Load == /\ running /\ asked /\ build # 0 /\ done
        /\ loaded' = build /\ build' = 0 /\ done' = FALSE
        /\ UNCHANGED <<check, running, asked, dropped>>

End == /\ running /\ running' = FALSE /\ loaded' = 0
       /\ UNCHANGED <<check, asked, build, done, dropped>>

Next == Start \/ Ask \/ Finish \/ Load \/ End
Spec == Init /\ [][Next]_vars

\* The code run is the running check's own.
OwnCode == loaded # 0 => running /\ loaded = check
\* cc's work is never orphaned: a build is abandoned, or loaded, not overwritten.
NoneDropped == dropped = 0
TypeOK == check \in 0 .. Checks /\ build \in 0 .. Checks /\ loaded \in 0 .. Checks /\ dropped \in Nat
====
