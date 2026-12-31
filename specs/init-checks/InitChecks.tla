---- MODULE InitChecks ----
(***************************************************************************)
(* -jit checks an initial state stored packed by the invariants' code, on *)
(* its words, once that code is built: if each invariant holds there, the *)
(* engine does not check them again; if one is false, or the code cannot  *)
(* say (-1: a value it does not know, an error), the engine checks the     *)
(* state as it does every other, and reports what it finds. The engine     *)
(* checks the invariants in order, reporting the first false one, or with  *)
(* -continue each false one, and stops at an error.                        *)
(*                                                                          *)
(* A state is a sequence of invariant results: "T", "F", or "E" (the       *)
(* invariant fails to evaluate). The code's answer for it is "all" (each   *)
(* T), "no" (one is F before any E), or "unknown" (an E first, or a value  *)
(* the code does not know: Unknown).                                       *)
(*                                                                          *)
(* Guarantees: the engine's reports for each initial state, in order, are  *)
(* those it makes when it checks every state itself (Same). Skip picks the *)
(* rule: "all", as built; the hunts "unknown" (a state the code cannot say *)
(* of is not checked again: its error is lost) and "first" (the code       *)
(* answers by the first invariant alone).                                  *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS N,     \* the invariants
          M,     \* the initial states
          Skip   \* "all", as built, or "unknown", "first"

Kinds == {"T", "F", "E"}

\* The engine on one state: the reports, "F" i for invariant i false, or
\* "E" i for an error, which stops it. Going on (-continue), each false one.
RECURSIVE Engine(_, _)
Engine(st, i) ==
  IF i > Len(st) THEN <<>>
  ELSE CASE st[i] = "T" -> Engine(st, i + 1)
         [] st[i] = "F" -> <<<<"F", i>>>> \o Engine(st, i + 1)
         [] st[i] = "E" -> <<<<"E", i>>>>

\* The code's answer, the state's results and whether it knows each value.
RECURSIVE Code(_, _)
Code(st, i) ==
  IF i > Len(st) THEN "all"
  ELSE CASE st[i] = "T" -> Code(st, i + 1)
         [] st[i] = "F" -> "no"
         [] st[i] = "E" -> "unknown"

Answer(st, known) ==
  IF ~known THEN "unknown"
  ELSE IF Skip = "first" THEN (IF st[1] = "T" THEN "all" ELSE Code(st, 1))
  ELSE Code(st, 1)

Skipped(st, known) == Answer(st, known) = "all" \/ (Skip = "unknown" /\ Answer(st, known) = "unknown")

RECURSIVE Flat(_)
Flat(ss) == IF ss = <<>> THEN <<>> ELSE Head(ss) \o Flat(Tail(ss))

\* Every state's reports, with the state's index; an error stops the check.
RECURSIVE Run(_, _, _, _)
Run(sts, ks, i, lowered) ==
  IF i > Len(sts) THEN <<>>
  ELSE LET r == IF lowered /\ Skipped(sts[i], ks[i]) THEN <<>> ELSE Engine(sts[i], 1)
           out == [j \in 1 .. Len(r) |-> <<i, r[j]>>]
       IN IF \E j \in 1 .. Len(r) : r[j][1] = "E" THEN out
          ELSE out \o Run(sts, ks, i + 1, lowered)

VARIABLES states, known
Init == states \in [1 .. M -> [1 .. N -> Kinds]] /\ known \in [1 .. M -> BOOLEAN]
Spec == Init /\ [][FALSE]_<<states, known>>

Same == Run(states, known, 1, TRUE) = Run(states, known, 1, FALSE)
====
