---- MODULE RecUnfold ----
(***************************************************************************)
(* -comp unrolls a RECURSIVE operator at lowering time, as GameOfLife's    *)
(* Sum(f, S): where S is a constant at the site and has at most Bound      *)
(* elements, each level's IF S = {}, CHOOSE x \in S : TRUE and S \ {x}     *)
(* are computed once, and what is left is f[x1] + (f[x2] + ...), in that   *)
(* order. Elsewhere the engine computes the call, at each state.           *)
(*                                                                          *)
(* The fold here is not commutative (it lists what it takes), so that the  *)
(* order of the elements shows. f[x] is an error where x is not in f's     *)
(* domain; the first error in the engine's order is the one reported.      *)
(*                                                                          *)
(* Guarantees: the unrolled code gives the engine's value, or the engine's *)
(* error at the same element; a set that is not constant, or too large,    *)
(* is the engine's.                                                         *)
(*                                                                          *)
(* Not modelled, and pinned by tests/spec: with -coverage no lowered code  *)
(* runs, so the engine counts every call; an error in unrolled code is not *)
(* reported by it: the state goes to the engine, which reports it, with    *)
(* its location and trace. The element the error is at is the engine's     *)
(* only if the unrolled terms fail in its order, which is what Same says.  *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Elems, Bound,
          Pick,     \* the unroller's CHOOSE: "tlc" (the engine's, the least), as built, or "most"
          Deep,     \* "fallback", as built: a set past Bound is the engine's; "cut": unrolled to Bound levels
          Order     \* the order the unrolled terms run: "left", as built, or "right"

Least(S) == CHOOSE x \in S : \A y \in S : x <= y
Most(S) == CHOOSE x \in S : \A y \in S : x >= y

\* The engine: x, then the rest, its first error that of the first x not in dom.
RECURSIVE Engine(_, _)
Engine(S, dom) == IF S = {} THEN [err |-> 0, val |-> <<>>]
                  ELSE LET x == Least(S) IN
                       IF x \notin dom THEN [err |-> x, val |-> <<>>]
                       ELSE LET r == Engine(S \ {x}, dom) IN
                            IF r.err # 0 THEN r ELSE [err |-> 0, val |-> <<x>> \o r.val]

\* The unroller: the elements in the order its CHOOSE takes them, at most n of them.
RECURSIVE Picks(_, _)
Picks(S, n) == IF S = {} \/ n = 0 THEN <<>>
               ELSE LET x == IF Pick = "tlc" THEN Least(S) ELSE Most(S) IN <<x>> \o Picks(S \ {x}, n - 1)

Rev(s) == [i \in 1 .. Len(s) |-> s[Len(s) + 1 - i]]

\* The unrolled code: its terms run in Order; the first that fails is the error.
Run(terms, dom) ==
  LET run == IF Order = "left" THEN terms ELSE Rev(terms)
      bad == {i \in 1 .. Len(run) : run[i] \notin dom}
  IN IF bad = {} THEN [err |-> 0, val |-> terms]
     ELSE [err |-> run[Least(bad)], val |-> <<>>]

Unrolls(S, constant) == constant /\ (Cardinality(S) <= Bound \/ Deep = "cut")
Lowered(S, dom, constant) == IF Unrolls(S, constant) THEN Run(Picks(S, Bound), dom) ELSE Engine(S, dom)

\* A site: its set, whether it is a constant there, and f's domain.
VARIABLES set, constant, dom
vars == <<set, constant, dom>>
Init == set \in SUBSET Elems /\ constant \in BOOLEAN /\ dom \in SUBSET Elems
Spec == Init /\ [][FALSE]_vars

\* The value, or the error and where, the engine's.
Same == Lowered(set, dom, constant) = Engine(set, dom)
====
