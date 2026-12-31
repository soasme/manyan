---- MODULE EnabledEdges ----
(***************************************************************************)
(* ENABLED A at a state, answered from what the search recorded when it   *)
(* expanded the state, in liveness checks (fairness, and ENABLED in a     *)
(* temporal property), not evaluated again.                                *)
(*                                                                          *)
(* What the search records of a state s it has expanded: edges[s], the    *)
(* steps to the states kept, each (target, action) once by target, with   *)
(* the action that found it first (add_edge); and acts[s], every action   *)
(* that found a step, which dedup by target does not lose. A successor    *)
(* outside the model (CONSTRAINT) is not kept: no edge, no action. A state*)
(* not expanded yet, as at a prefix cut of TLC's temporal checks, has     *)
(* neither.                                                                *)
(*                                                                          *)
(* ENABLED A is TLC's: A has a step from s, whatever the constraints say. *)
(* A is a set of the search's actions: Next is all of them, a disjunct is *)
(* one, and <<Next>>_v those steps of Next that change v.                 *)
(*                                                                          *)
(* Guarantees (Same): every answer the recorded edges give equals the     *)
(* evaluation of ENABLED A, for any relation of the actions; where they   *)
(* cannot give one, the evaluation is made, as before. Mode picks the     *)
(* answers: "as_built", or a hunt, a wrong answer Same must see:          *)
(*   "unexpanded"  the edges of a state not expanded yet (none: FALSE),   *)
(*   "constrained" the edges where CONSTRAINT cut a successor,            *)
(*   "strengthened" Next's edges for Next /\ Q, a strengthened conjunct,  *)
(*   "by_edge"     an action's by the label an edge keeps (the first),    *)
(*   "stutter"     <<Next>>_v as Next: a step that leaves v counts.       *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Mode, Cut

States == 1..3
Acts == 1..2
Pairs == States \X States
Val(s) == IF s = 3 THEN 1 ELSE 0           \* v, the subscript of <<Next>>_v
Q == {p \in Pairs : p[1] < p[2]}           \* the conjunct strengthening Next

VARIABLES rel, done, edges, acts

Succ(s, a) == {t \in States : <<s, t>> \in rel[a]}
Kept(s, a) == {t \in Succ(s, a) : t \notin Cut}

\* Edges as add_edge keeps them: the first action to find a target labels it.
Edges(s) == {<<t, CHOOSE a \in Acts : t \in Kept(s, a) /\ \A b \in Acts : t \in Kept(s, b) => a <= b>> :
              t \in UNION {Kept(s, a) : a \in Acts}}

Init == /\ rel \in [Acts -> SUBSET Pairs]
        /\ done = {}
        /\ edges = [s \in States |-> {}]
        /\ acts = [s \in States |-> {}]

Expand(s) == /\ s \notin done
             /\ done' = done \cup {s}
             /\ edges' = [edges EXCEPT ![s] = Edges(s)]
             /\ acts' = [acts EXCEPT ![s] = {a \in Acts : Kept(s, a) # {}}]
             /\ UNCHANGED rel

Finished == done = States /\ UNCHANGED <<rel, done, edges, acts>>
Next == (\E s \in States : Expand(s)) \/ Finished
Spec == Init /\ [][Next]_<<rel, done, edges, acts>>

(* ENABLED, evaluated: the steps of the actions in A from s, kept in the  *)
(* model or not, with g telling which steps count.                        *)
Eval(s, A, g) == \E a \in A : \E t \in Succ(s, a) : g[s, t]
Any == [s \in States, t \in States |-> TRUE]
Moves == [s \in States, t \in States |-> Val(s) # Val(t)]
Strong == [s \in States, t \in States |-> <<s, t>> \in Q]

Asked == {"next", "action", "angle", "strong"}

Truth(s, kind, a) ==
    CASE kind = "next"   -> Eval(s, Acts, Any)
      [] kind = "action" -> Eval(s, {a}, Any)
      [] kind = "angle"  -> Eval(s, Acts, Moves)
      [] kind = "strong" -> Eval(s, Acts, Strong)

\* The answer the edges give; the evaluation, where they may not: a state
\* not expanded, a model with constraints, a conjunct strengthening Next.
FromEdges(s, kind, a) ==
    CASE kind = "next"   -> edges[s] # {}
      [] kind = "action" -> IF Mode = "by_edge" THEN \E e \in edges[s] : e[2] = a ELSE a \in acts[s]
      [] kind = "angle"  -> IF Mode = "stutter" THEN edges[s] # {} ELSE \E e \in edges[s] : Val(s) # Val(e[1])
      [] kind = "strong" -> edges[s] # {}

Given(s, kind, a) ==
    IF (s \in done \/ Mode = "unexpanded") /\ (Cut = {} \/ Mode = "constrained")
       /\ (kind # "strong" \/ Mode = "strengthened")
    THEN FromEdges(s, kind, a) ELSE Truth(s, kind, a)

Same == \A s \in States, kind \in Asked, a \in Acts : Given(s, kind, a) = Truth(s, kind, a)

TypeOK == /\ done \subseteq States /\ \A s \in States : edges[s] \subseteq States \X Acts
====
