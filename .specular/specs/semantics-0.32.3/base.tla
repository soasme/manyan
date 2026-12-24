-------------------------------- MODULE base --------------------------------
(***************************************************************************)
(* Manyan 0.32.3 (2cfff049): what a specification means, where the answer  *)
(* depends on order. Two machines that share no state:                     *)
(*                                                                         *)
(*   Evaluator   bindings, closures, caches, arenas (Scenarios 1 and 2)    *)
(*   Search      symmetry, view, constraints, routing (Scenarios 3 and 4)  *)
(*                                                                         *)
(* `runs` picks the one that does, so that their states do not multiply;   *)
(* the other keeps its initial state. What passes between them in the code *)
(* is a state's values and its fingerprint: the Evaluator's Fingerprint and*)
(* ReadIsDenotation say when those are right, and the Search takes them as *)
(* right.                                                                  *)
(***************************************************************************)
EXTENDS Evaluator, Search

CONSTANT Components    \* those explored: a subset of {"Eval", "Search"}

VARIABLE runs

vars == <<evars, svars, runs>>

(* One model for the machine that does not run. *)
Idling == CHOOSE x \in Models : TRUE
SearchIdle ==
    /\ m = Idling /\ step = "end" /\ group = {} /\ flip = 1
    /\ route = [box |-> "none", act |-> "none"]
    /\ seen = <<>> /\ edges = <<>> /\ at = 0 /\ todo = <<>>
    /\ found = {} /\ taken = {} /\ nsteps = 0 /\ verdict = "running" /\ lasso = <<>>

Init ==
    /\ runs \in Components
    /\ EvalInit
    /\ IF runs = "Search" THEN SearchInit ELSE SearchIdle

Next ==
    \/ runs = "Eval" /\ EvalNext /\ UNCHANGED <<svars, runs>>
    \/ runs = "Search" /\ SearchNext /\ UNCHANGED <<evars, runs>>

Spec == Init /\ [][Next]_vars
=============================================================================
