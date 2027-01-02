---- MODULE ApalacheFound ----
(***************************************************************************)
(* Where a spec that EXTENDS Apalache or Variants finds them. The check    *)
(* Manyan runs itself has them built in. For -backend, a checker with a    *)
(* way to search a library is given a scratch directory that holds the     *)
(* project's tlasm_modules and the two modules; one with no way is told    *)
(* so, as for tlasm_modules (specs/backend-library). The order is the      *)
(* spec's own copy, then the user's library, then tlasm_modules, then the  *)
(* modules built in: a copy of the user's is never replaced. Nothing is    *)
(* written in the project. Checker Apalache has both of its own.           *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Modes,     \* the checks: "explicit", "simulate", "jit", "backend"
          Ways,      \* the ways of a backend checker to search a library
          Scratch,   \* where the scratch directory is: "tmp" or "project"
          Given      \* the scratch directory is given to a checker that has a way

VARIABLES mode, way, own, user, project, found, said, wrote, phase

vars == <<mode, way, own, user, project, found, said, wrote, phase>>

Init == /\ phase = "idle" /\ mode = "" /\ way = "" /\ own = FALSE /\ user = FALSE
        /\ project = FALSE /\ found = "" /\ said = FALSE /\ wrote = FALSE

\* The copy the check reads of the module, in order.
Read(m, w, o, u, pr) ==
    IF o THEN "spec"                                   \* the spec's directory, first
    ELSE IF m # "backend" THEN IF u THEN "user" ELSE IF pr THEN "project" ELSE "builtin"
    ELSE IF w = "none" THEN "none"
    ELSE IF w = "option" /\ u THEN "user"              \* the user's library stands
    ELSE IF ~Given THEN "none"
    ELSE IF pr THEN "project" ELSE "builtin"

Step == /\ phase = "idle"
        /\ \E m \in Modes, w \in Ways, o, u, pr \in BOOLEAN :
              /\ mode' = m /\ way' = w /\ own' = o /\ user' = u /\ project' = pr
              /\ found' = Read(m, w, o, u, pr)
              /\ said' = (m = "backend" /\ w = "none")
              /\ wrote' = (m = "backend" /\ Scratch = "project" /\ w # "none")
              /\ phase' = "done"

Next == Step \/ (phase = "done" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

TypeOK == /\ phase \in {"idle", "done"}
          /\ found \in {"", "spec", "user", "project", "builtin", "none"}

\* The check Manyan runs, whatever its mode, finds the module.
Own == phase = "done" /\ mode # "backend" => found # "none"

\* A checker with a way to search a library finds it, unless the spec's own copy is read first.
Visible == phase = "done" /\ mode = "backend" /\ way # "none" => found # "none"

\* A copy the user put in reach is the one read: the spec's, then the user's library, then the project's.
OwnWins == phase = "done" /\ own => found = "spec"
UserWins == phase = "done" /\ ~own /\ user /\ (mode # "backend" \/ way = "option") => found = "user"
ProjectBeatsBuiltin == phase = "done" /\ ~own /\ ~user /\ project /\ found # "none" => found = "project"

\* A checker with no way is told that it has none.
NoWaySaid == phase = "done" /\ mode = "backend" /\ way = "none" /\ ~own => said

\* Nothing is written in the project.
NothingWritten == ~wrote
====
