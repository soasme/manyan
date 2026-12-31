---- MODULE ConstFold ----
(***************************************************************************)
(* -jit folds the constants of its lowered code before it runs it: a node *)
(* of constants alone is computed once (GameOfLife's x = 0 and x > N of a  *)
(* cell whose x is known), an IF of a constant guard is its arm, and an    *)
(* AND (an OR alike) is decided by its leading constants. A constant whose *)
(* computing fails is left as it was, to fail as it runs, where the        *)
(* lowered code gives the state's action to the engine.                    *)
(*                                                                          *)
(* An AND of terms, in order: "T" and "F" constants, "E" a constant that  *)
(* fails (1 \div 0), "X" the state's: x, or an error where the state has  *)
(* one (bad). The engine takes them left to right, and stops at the first  *)
(* FALSE or error.                                                         *)
(*                                                                          *)
(* Guarantees: what the check reports is the engine's: the value, or the   *)
(* engine's error and which term (Same). Fold picks the rule: "leading",   *)
(* as built; the hunts "anywhere" (a FALSE anywhere folds the AND: an      *)
(* error before it is lost) and "error" (a constant that fails is folded   *)
(* as TRUE).                                                               *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS N,     \* the number of terms
          Fold   \* "leading", as built, or "anywhere", "error"

Kinds == {"T", "F", "E", "X"}

\* The engine: the first FALSE, or the first error and where, else TRUE.
RECURSIVE Engine(_, _, _, _)
Engine(ts, i, x, bad) ==
  IF i > Len(ts) THEN [err |-> 0, val |-> TRUE]
  ELSE CASE ts[i] = "T" -> Engine(ts, i + 1, x, bad)
         [] ts[i] = "F" -> [err |-> 0, val |-> FALSE]
         [] ts[i] = "E" -> [err |-> i, val |-> FALSE]
         [] ts[i] = "X" -> IF bad THEN [err |-> i, val |-> FALSE]
                           ELSE IF x THEN Engine(ts, i + 1, x, bad) ELSE [err |-> 0, val |-> FALSE]

Const(k) == k \in {"T", "F"} \/ (Fold = "error" /\ k = "E")
Lead(ts) == LET n == CHOOSE n \in 0 .. Len(ts) : (\A i \in 1 .. n : Const(ts[i])) /\ (n = Len(ts) \/ ~Const(ts[n + 1]))
            IN [i \in 1 .. n |-> ts[i]]
Falsy(k) == k = "F"

\* What folding makes of the AND: a constant, or the terms as they were.
Folded(ts) ==
  CASE Fold = "anywhere" /\ \E i \in 1 .. Len(ts) : Falsy(ts[i]) -> [const |-> TRUE, val |-> FALSE]
    [] \E i \in 1 .. Len(Lead(ts)) : Falsy(Lead(ts)[i]) -> [const |-> TRUE, val |-> FALSE]
    [] Len(Lead(ts)) = Len(ts) -> [const |-> TRUE, val |-> TRUE]
    [] OTHER -> [const |-> FALSE, val |-> FALSE]

\* What the check reports: the folded constant, or the terms run as the
\* engine runs them, an error giving the action to the engine, which
\* reports what it finds.
Reported(ts, x, bad) ==
  LET f == Folded(ts) IN
  IF f.const THEN [err |-> 0, val |-> f.val] ELSE Engine(ts, 1, x, bad)

VARIABLES terms, x, bad
vars == <<terms, x, bad>>
Init == terms \in UNION {[1 .. n -> Kinds] : n \in 0 .. N} /\ x \in BOOLEAN /\ bad \in BOOLEAN
Spec == Init /\ [][FALSE]_vars

Same == Reported(terms, x, bad) = Engine(terms, 1, x, bad)
====
