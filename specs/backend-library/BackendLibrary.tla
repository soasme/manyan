---- MODULE BackendLibrary ----
(***************************************************************************)
(* -backend gives a checker the project's tlasm_modules (#2004, #2075,     *)
(* #2076). A checker has one way to find a module that is not in the      *)
(* spec's directory, from its own source:                                  *)
(*                                                                         *)
(*   "option"  a library path, an option or a variable, for any module     *)
(*   "bare"    a library path, searched only for a module named without    *)
(*             a directory (TLC, stla, tlac, tlc-static)                   *)
(*   "spec"    nothing but the spec's directory (Apalache, tla-rs)         *)
(*   "none"    nothing                                                     *)
(*                                                                         *)
(* The user runs the check from the project, or from its parent, with the *)
(* spec's own copy of the module beside it or not. Manyan runs a "bare"    *)
(* checker in the spec's directory, with the module named without one; it  *)
(* gives a "spec" checker a scratch directory of links to the spec's       *)
(* directory and to tlasm_modules. It writes nothing in the project.       *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Checkers,
          Way,       \* a function from a checker to its way
          ChDir,     \* a "bare" checker runs in the spec's directory
          Links,     \* a "spec" checker is given links
          LinkIn     \* where the links are made: "scratch" or "project"

VARIABLES phase,     \* "idle", then "done"
          checker,   \* the checker run
          at,        \* where the user runs it: "inside" the project or "outside" it
          own,       \* the spec's directory has its own copy of the module
          cwd,       \* where the checker runs: "user" (as the user did) or "specdir"
          named,     \* the spec is named "bare" or with a "path"
          found,     \* which copy of the module the checker read
          wrote,     \* what Manyan wrote in the project
          said       \* Manyan said that the modules are not visible to the checker

vars == <<phase, checker, at, own, cwd, named, found, wrote, said>>

\* The configs' Way: one checker of each.
WayOf == [c \in {"a", "b", "c", "d"} |-> CASE c = "a" -> "option" [] c = "b" -> "bare" [] c = "c" -> "spec" [] OTHER -> "none"]

Init == /\ phase = "idle" /\ checker = "" /\ at = "" /\ own = FALSE
        /\ cwd = "" /\ named = "" /\ found = "" /\ wrote = {} /\ said = FALSE

Run(c, where, copy) ==
    LET w == Way[c]
        spec == w = "bare" /\ ChDir /\ where = "outside"
        dir == IF spec THEN "specdir" ELSE "user"
        name == IF spec \/ where = "inside" THEN "bare" ELSE "path"
        linked == w = "spec" /\ Links
        read == IF copy THEN "own"
                ELSE IF w \in {"option", "bare"} /\ (w = "option" \/ name = "bare") THEN "library"
                ELSE IF linked THEN "library"
                ELSE "none"
    IN /\ phase' = "done" /\ checker' = c /\ at' = where /\ own' = copy
       /\ cwd' = dir /\ named' = name /\ found' = read
       /\ wrote' = IF linked /\ LinkIn = "project" THEN {"links"} ELSE {}
       /\ said' = (w = "none")

Next == \/ /\ phase = "idle"
           /\ \E c \in Checkers, where \in {"inside", "outside"}, copy \in BOOLEAN : Run(c, where, copy)
        \/ phase = "done" /\ UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK == /\ phase \in {"idle", "done"}
          /\ found \in {"", "own", "library", "none"}
          /\ wrote \subseteq {"links"}

\* The spec's own copy of a module wins over tlasm_modules'.
OwnWins == phase = "done" /\ own => found = "own"

\* A checker with a way to find a library module finds it, from either directory.
Visible == phase = "done" /\ ~own /\ Way[checker] # "none" => found = "library"

\* A checker with no way is told so, and does not pass for one that has it.
NoWaySaid == phase = "done" /\ ~own /\ found = "none" => said

\* No link, scratch file or module is written in the user's project.
NothingWritten == wrote = {}
====
