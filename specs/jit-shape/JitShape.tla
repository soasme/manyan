---- MODULE JitShape ----
(***************************************************************************)
(* -jit recognises a whole operator definition by its shape, and lowers it *)
(* to one loop. The first shape is the standard Maximum of PaxosCommit:    *)
(*                                                                         *)
(*   Maximum(S) == LET Max[T \in SUBSET S] ==                              *)
(*                       IF T = {} THEN c                                  *)
(*                       ELSE LET n == CHOOSE n \in T : TRUE               *)
(*                                r == Max[T \ {n}]                        *)
(*                            IN IF n >= r THEN n ELSE r                   *)
(*                 IN Max[S]                                               *)
(*                                                                         *)
(* (">" for ">=", and "<=", "<" for a Minimum; a RECURSIVE Max(_) written  *)
(* otherwise is not matched, and runs as before.) The value is the fold of *)
(* the comparison over the elements started at c: the constant c is one    *)
(* of the numbers compared, not only the value of the empty set. Lowered,  *)
(* it is a loop over S's members, which never builds the sets of the       *)
(* recursion.                                                              *)
(*                                                                         *)
(* An operator is matched only when its definition is exactly the shape:   *)
(* c an integer constant (a model value is not: comparing with it is an    *)
(* error), T \ {n} the call's argument, the comparison one of the four.    *)
(* Any other definition is the engine's, as before.                        *)
(*                                                                         *)
(* Guarantees: a matched operator returns what the engine's evaluation     *)
(* returns on every argument: the number, c for the empty set, and the     *)
(* engine's error where an element is not a number (the loop meets an      *)
(* element it cannot compare and gives the call to the engine, which       *)
(* reports it). A definition that is not the shape is never matched.       *)
(*                                                                         *)
(* Not modelled, and pinned by tests/spec: the set an element is read from *)
(* (a subset's words, an image table, a set's ids), and -coverage, where   *)
(* no lowered code runs.                                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Universe,   \* the values a set may hold, numbers and Other
          Other,      \* a value that is no number (a model value)
          Order,      \* the engine's order of them (its CHOOSE takes the first of T in it)
          Consts,     \* the constants a definition's empty case may be
          Matcher,    \* "exact" (as built), "loose" (any comparison), "any" (no test of the constant)
          Direction,  \* "shape" (the comparison says Maximum or Minimum, as built), or "max" for both
          Scan,       \* "give" (an element that is no number: the engine's, as built), or "skip"
          Start       \* "def" (the scan starts at the definition's c, as built), or "none" (at the first element)

OrderDef == <<Other, 3, 1, 0>>   \* the config's Order

Idx(x) == CHOOSE i \in 1 .. Len(Order) : Order[i] = x
First(T) == CHOOSE x \in T : \A y \in T : Idx(x) <= Idx(y)

\* A result is a value, or an error and its operands, as the engine reports it.
Val(v) == [err |-> <<>>, val |-> v]
Err(a, b) == [err |-> <<a, b>>, val |-> 0]

Cmps == {"ge", "gt", "le", "lt", "eq"}
Holds(cmp, a, b) == CASE cmp = "ge" -> a >= b
                      [] cmp = "gt" -> a > b
                      [] cmp = "le" -> a <= b
                      [] cmp = "lt" -> a < b
                      [] cmp = "eq" -> a = b

\* The engine: Max[T], T a subset of the Universe, as the definition says.
\* The first error is the one met first: the recursion's, then the comparison's.
RECURSIVE Engine(_, _)
Engine(def, T) ==
  IF T = {} THEN Val(def.c)
  ELSE LET n == First(T)
           r == Engine(def, T \ {n})
       IN IF r.err # <<>> THEN r
          ELSE IF n \notin Int \/ r.val \notin Int THEN Err(n, r.val)
          ELSE IF Holds(def.cmp, n, r.val) THEN Val(n) ELSE r

\* What the matcher accepts of a definition: its c and its comparison.
Matches(def) ==
  CASE Matcher = "exact" -> def.c \in Int /\ def.cmp \in {"ge", "gt", "le", "lt"}
    [] Matcher = "loose" -> def.c \in Int /\ def.cmp \in Cmps
    [] Matcher = "any"   -> def.cmp \in {"ge", "gt", "le", "lt"}

IsMax(def) == Direction = "max" \/ def.cmp \in {"ge", "gt"}

RECURSIVE Fold(_, _, _)
Fold(def, T, acc) ==
  IF T = {} THEN acc
  ELSE LET x == First(T)
       IN Fold(def, T \ {x}, IF acc \notin Int THEN acc
                             ELSE IF IsMax(def) THEN IF x > acc THEN x ELSE acc
                                                ELSE IF x < acc THEN x ELSE acc)

\* The lowered code: one pass over T's members, started at c.
Loop(def, T) ==
  LET nums == {x \in T : x \in Int}
      first == IF Start = "def" \/ nums = {} THEN def.c
               ELSE IF IsMax(def) THEN CHOOSE x \in nums : \A y \in nums : y <= x
                    ELSE CHOOSE x \in nums : \A y \in nums : x <= y
  IN IF nums # T /\ Scan = "give" THEN Engine(def, T)
     ELSE IF Start = "def" THEN Val(Fold(def, nums, def.c))
     ELSE Val(first)

Lowered(def, T) == IF Matches(def) THEN Loop(def, T) ELSE Engine(def, T)

VARIABLES def, set
vars == <<def, set>>
Init == /\ def \in [c : Consts, cmp : Cmps]
        /\ set \in SUBSET Universe
Spec == Init /\ [][FALSE]_vars

\* The value, or the error and where: the engine's.
Same == Lowered(def, set) = Engine(def, set)
====
