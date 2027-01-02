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
(*                                                                         *)
(* The module is the project's, or one Manyan has built in (Apalache,      *)
(* Variants), which the project has none of: a "option" or "bare" checker  *)
(* is given a scratch library that holds its text, and a "spec" checker    *)
(* is told that it is not (Apalache, which has both of its own, is not).   *)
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
          from,      \* the module is "tlasm_modules" (the project's) or "builtin"
          cwd,       \* where the checker runs: "user" (as the user did) or "specdir"
          named,     \* the spec is named "bare" or with a "path"
          found,     \* which copy of the module the checker read
          wrote,     \* what Manyan wrote in the project
          said       \* Manyan said that the modules are not visible to the checker

vars == <<phase, checker, at, own, from, cwd, named, found, wrote, said>>

\* The configs' Way: one checker of each.
WayOf == [c \in {"a", "b", "c", "d"} |-> CASE c = "a" -> "option" [] c = "b" -> "bare" [] c = "c" -> "spec" [] OTHER -> "none"]

Init == /\ phase = "idle" /\ checker = "" /\ at = "" /\ own = FALSE /\ from = ""
        /\ cwd = "" /\ named = "" /\ found = "" /\ wrote = {} /\ said = FALSE

Run(c, where, copy, src) ==
    LET w == Way[c]
        spec == w = "bare" /\ ChDir /\ where = "outside"
        dir == IF spec THEN "specdir" ELSE "user"
        name == IF spec \/ where = "inside" THEN "bare" ELSE "path"
        linked == w = "spec" /\ Links /\ src = "tlasm_modules"
        read == IF copy THEN "own"
                ELSE IF w \in {"option", "bare"} /\ (w = "option" \/ name = "bare") THEN "library"
                ELSE IF linked THEN "library"
                ELSE "none"
    IN /\ phase' = "done" /\ checker' = c /\ at' = where /\ own' = copy /\ from' = src
       /\ cwd' = dir /\ named' = name /\ found' = read
       /\ wrote' = IF linked /\ LinkIn = "project" THEN {"links"} ELSE {}
       /\ said' = (w = "none" \/ (w = "spec" /\ src = "builtin"))

Next == \/ /\ phase = "idle"
           /\ \E c \in Checkers, where \in {"inside", "outside"}, copy \in BOOLEAN, src \in {"tlasm_modules", "builtin"} :
                Run(c, where, copy, src)
        \/ phase = "done" /\ UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK == /\ phase \in {"idle", "done"}
          /\ found \in {"", "own", "library", "none"}
          /\ from \in {"", "tlasm_modules", "builtin"}
          /\ wrote \subseteq {"links"}

\* The spec's own copy of a module wins over tlasm_modules'.
OwnWins == phase = "done" /\ own => found = "own"

\* A checker with a way to find a library module finds it, from either directory;
\* one Manyan has built in, a "spec" checker is not given.
Visible == phase = "done" /\ ~own /\ Way[checker] # "none" /\ (from = "tlasm_modules" \/ Way[checker] # "spec") => found = "library"

\* A checker with no way is told so, and does not pass for one that has it.
NoWaySaid == phase = "done" /\ ~own /\ found = "none" => said

\* No link, scratch file or module is written in the user's project.
NothingWritten == wrote = {}
====
