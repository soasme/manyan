---- MODULE JitIncInv ----
(***************************************************************************)
(* -jit checks a successor's invariants only where the variables an        *)
(* invariant reads changed from the state it is a step from: an invariant  *)
(* whose variables hold the same values there holds again, as it held at   *)
(* the state expanded (an invariant's value is a function of the variables *)
(* it reads). The variables are compared by their words, exactly; the      *)
(* invariants are run in order, as without the skip, so the first one that *)
(* is false, or fails to evaluate, is the same, on the same state.         *)
(*                                                                         *)
(* A state is the values of Vars. Invariant i reads the variables          *)
(* Reads[i], and its result on a state is Tab[i] of those values: "T",     *)
(* "F", or "E" (it fails to evaluate). A run is a path of M states, each   *)
(* a step from the one before; the first has no step to skip from. The     *)
(* engine checks every invariant of every state, in order, and reports     *)
(* the first not "T": its state, kind and invariant, and stops (or, with   *)
(* -continue, reports each "F" and stops at an "E").                       *)
(*                                                                         *)
(* Guarantees: the reports of the incremental check, in order, are the     *)
(* engine's (Same). Rule picks the skip: "built"; the hunts "nomask" (an   *)
(* invariant skipped whatever changed), "hash" (variables compared by a    *)
(* hash, which may be equal for values that are not), "continue" (skipped  *)
(* with -continue, where the state expanded may have had a false one).     *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Vars,      \* the state variables
          Val,       \* their values
          Reads,     \* Reads[i]: the variables invariant i reads
          M,         \* the states of a path
          Continue,  \* -continue: a false invariant is reported, and the check goes on
          Hash,      \* a hash of a value: what the hunt "hash" compares
          Rule       \* "built", "nomask", "hash" or "continue"

\* The configurations' Reads and Hash.
TwoReads == <<{1}, {2}>>
Collides == [v \in {0, 1} |-> 0]

N == Len(Reads)
Kinds == {"T", "F", "E"}

Proj(x, D) == [v \in D |-> x[v]]
Parts(i) == {Proj(x, Reads[i]) : x \in [Vars -> Val]}
Res(tab, i, x) == tab[i][Proj(x, Reads[i])]

\* Whether invariant i reads what it read at x, at y.
Equal(x, y, i) ==
  CASE Rule = "nomask" -> TRUE
    [] Rule = "hash" -> \A v \in Reads[i] : Hash[x[v]] = Hash[y[v]]
    [] OTHER -> \A v \in Reads[i] : x[v] = y[v]

\* Invariant i of state k is not run, taken as true.
Skipped(path, k, i) ==
  /\ k > 1
  /\ (~Continue \/ Rule = "continue")
  /\ Equal(path[k - 1], path[k], i)

\* The reports of state k, by the invariants from i on, each run unless skip.
RECURSIVE Reports(_, _, _, _, _)
Reports(tab, path, k, i, skip) ==
  IF i > N THEN <<>>
  ELSE LET r == IF skip /\ Skipped(path, k, i) THEN "T" ELSE Res(tab, i, path[k])
       IN CASE r = "T" -> Reports(tab, path, k, i + 1, skip)
            [] r = "F" -> IF Continue THEN <<<<k, "F", i>>>> \o Reports(tab, path, k, i + 1, skip)
                          ELSE <<<<k, "F", i>>>>
            [] r = "E" -> <<<<k, "E", i>>>>

\* The check from state k: it ends at the first state with a report, unless
\* it only reported false invariants and goes on.
RECURSIVE Run(_, _, _, _)
Run(tab, path, k, skip) ==
  IF k > M THEN <<>>
  ELSE LET r == Reports(tab, path, k, 1, skip)
       IN IF r = <<>> \/ (Continue /\ \A j \in 1 .. Len(r) : r[j][2] = "F")
          THEN r \o Run(tab, path, k + 1, skip)
          ELSE r

VARIABLES tab, path
Init == /\ path \in [1 .. M -> [Vars -> Val]]
        /\ tab \in {t \in [1 .. N -> UNION {[Parts(i) -> Kinds] : i \in 1 .. N}] :
                      \A i \in 1 .. N : DOMAIN t[i] = Parts(i)}
Spec == Init /\ [][FALSE]_<<tab, path>>

Same == Run(tab, path, 1, TRUE) = Run(tab, path, 1, FALSE)
====
