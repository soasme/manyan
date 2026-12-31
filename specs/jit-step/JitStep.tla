---- MODULE JitStep ----
(***************************************************************************)
(* -jit writes the whole step of a successor as code: its fingerprint,     *)
(* the constraints and invariants, and one found(words, fp) call. The code *)
(* answers "seen", "new" (the words are added as they are), or "engine":   *)
(* the engine takes the successor as it takes every other (a state outside *)
(* the constraints, a false invariant, an error), and reports what it      *)
(* reports without -jit.                                                   *)
(*                                                                          *)
(* A state is NV words, each of 0 .. K-1. The engine's fingerprint folds   *)
(* the variables in order (Fp); the code's is written unrolled (StepFp).   *)
(* A successor's constraint is "T" or "F"; its invariants' result "T",     *)
(* "F", or "E" (they fail to evaluate). The engine, in order, for each     *)
(* successor: one seen before is only counted; a new one inside the        *)
(* constraints is added if the invariants hold; one outside them is kept   *)
(* in a set of its own, the first time its invariants are checked; a false *)
(* invariant, or an error, stops the check.                                *)
(*                                                                          *)
(* Guarantees: the code's fingerprint is the engine's of the same values   *)
(* (FpEqual), and the events of a step, in order, the states added and the *)
(* check's end are the engine's (Same). The hunts: "fp" (variables hashed  *)
(* in another order: a state seen is not found), "error" (an error counted *)
(* as holding: the state is added, the check goes on), "order" (the batch  *)
(* handled last to first: ids and the first error change).                 *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS NV,    \* variables
          K,     \* values of each
          M,     \* successors of the state
          Hunt   \* "none", as built, or "fp", "error", "order"

Words == [1 .. NV -> 0 .. K - 1]

\* The engine's fingerprint: the variables folded in order.
RECURSIVE FoldFp(_, _, _)
FoldFp(w, i, h) == IF i > NV THEN h ELSE FoldFp(w, i + 1, h * K + w[i])
Fp(w) == FoldFp(w, 1, 1)

\* The code's: unrolled, a term for each variable from its table; the hunt folds from the last.
RECURSIVE FoldRev(_, _, _)
FoldRev(w, i, h) == IF i < 1 THEN h ELSE FoldRev(w, i - 1, h * K + w[i])
StepFp(w) == IF Hunt = "fp" THEN FoldRev(w, NV, 1) ELSE Fp(w)

VARIABLES succs, con, inv, seen, outside
vars == <<succs, con, inv, seen, outside>>

Init == /\ succs \in [1 .. M -> Words]
        /\ con \in [Words -> {"T", "F"}]
        /\ inv \in [Words -> {"T", "F", "E"}]
        /\ seen \in SUBSET {Fp(w) : w \in Words}   \* stored by the engine
        /\ outside = {}
Spec == Init /\ [][FALSE]_vars

\* What the engine does with a successor of fingerprint f that is not seen: the event, the
\* sets after it, and whether the check ends.
Handle(w, f, sn, out) ==
  LET holds == inv[w]
      ev == IF holds = "T" THEN (IF con[w] = "T" THEN <<"add", f>> ELSE <<"outside">>)
            ELSE IF holds = "F" THEN <<"violation">> ELSE <<"error">>
  IN IF con[w] = "T" THEN
        [ev |-> ev, seen |-> IF holds = "T" THEN sn \cup {f} ELSE sn, out |-> out, stop |-> holds # "T"]
     ELSE IF f \in out THEN [ev |-> <<"outside">>, seen |-> sn, out |-> out, stop |-> FALSE]
     ELSE [ev |-> ev, seen |-> sn, out |-> IF holds = "T" THEN out \cup {f} ELSE out, stop |-> holds # "T"]

\* One successor by the engine, or by the code: found(words, fp) says seen, new or engine.
Engine(w, sn, out) ==
  IF Fp(w) \in sn THEN [ev |-> <<"known">>, seen |-> sn, out |-> out, stop |-> FALSE]
  ELSE Handle(w, Fp(w), sn, out)

CodeInv(w) == IF Hunt = "error" /\ inv[w] = "E" THEN "T" ELSE inv[w]

Coded(w, sn, out) ==
  LET f == StepFp(w) IN
  IF f \in sn THEN [ev |-> <<"known">>, seen |-> sn, out |-> out, stop |-> FALSE]
  ELSE IF con[w] = "T" /\ CodeInv(w) = "T"
       THEN [ev |-> <<"add", f>>, seen |-> sn \cup {f}, out |-> out, stop |-> FALSE]
       ELSE Handle(w, Fp(w), sn, out)

\* The events of the batch from i, with the sets at its end.
RECURSIVE Run(_, _, _, _, _)
Run(order, i, sn, out, coded) ==
  IF i > Len(order) THEN [ev |-> <<>>, seen |-> sn, out |-> out]
  ELSE LET r == IF coded THEN Coded(order[i], sn, out) ELSE Engine(order[i], sn, out)
       IN IF r.stop THEN [ev |-> r.ev, seen |-> r.seen, out |-> r.out]
          ELSE LET rest == Run(order, i + 1, r.seen, r.out, coded)
               IN [ev |-> r.ev \o rest.ev, seen |-> rest.seen, out |-> rest.out]

RECURSIVE Rev(_)
Rev(s) == IF s = <<>> THEN <<>> ELSE Rev(Tail(s)) \o <<Head(s)>>

Batch == IF Hunt = "order" THEN Rev(succs) ELSE succs

FpEqual == \A i \in 1 .. M : StepFp(succs[i]) = Fp(succs[i])
Same == Run(Batch, 1, seen, outside, TRUE) = Run(succs, 1, seen, outside, FALSE)
====
