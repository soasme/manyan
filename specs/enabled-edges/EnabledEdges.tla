---- MODULE EnabledEdges ----
(***************************************************************************)
(* ENABLED A at a state, answered from what the search recorded when it   *)
(* expanded the state, in liveness checks (fairness, and ENABLED in a     *)
(* temporal property), not evaluated again.                                *)
(*                                                                          *)
(* What the search records of a state s it has expanded: edges[s], the    *)
(* steps to the states kept, each (target, action) once by target, with   *)
(* the action that found it first (add_edge); acts[s], every action that  *)
(* found a step, which dedup by target does not lose; moves[s], those     *)
(* that found a step to another state; and dup[s], whether two actions    *)
(* found one target, so that its label hides one. A successor outside the *)
(* model (CONSTRAINT) is not kept: no edge, no action. A state not        *)
(* expanded yet, as at a prefix cut of TLC's temporal checks, has none.   *)
(*                                                                          *)
(* ENABLED A is TLC's: A has a step from s, whatever the constraints say. *)
(* A is a set of the search's actions: Next is all of them, a disjunct or *)
(* a call of one with its arguments is the actions split out of it, and   *)
(* <<A>>_v those steps of A that change v. Q /\ A, Q a predicate of the   *)
(* state alone, is Q and A. The same edges answer a step atom <<A>>_v on  *)
(* a step of s: by its label, where no target was found twice.            *)
(*                                                                          *)
(* Guarantees (Same): every answer the recorded edges give equals the     *)
(* evaluation of ENABLED A, for any relation of the actions; where they   *)
(* cannot give one, the evaluation is made, as before. Mode picks the     *)
(* answers: "as_built", or a hunt, a wrong answer Same must see:          *)
(*   "unexpanded"  the edges of a state not expanded yet (none: FALSE),   *)
(*   "constrained" the edges where CONSTRAINT cut a successor,            *)
(*   "strengthened" Next's edges for Next /\ Q, a strengthened conjunct,  *)
(*   "by_edge"     an action's by the label an edge keeps (the first),    *)
(*   "stutter"     <<Next>>_v as Next: a step that leaves v counts,         *)
(*   "as_acts"     <<A>>_v of an action as A: a step to s itself counts,    *)
(*   "partial"     <<A>>_v as a step to another state, where v is a part of *)
(*                 the state alone (VarsAll false),                         *)
(*   "by_label"    a step by its edge's label, where a target was found     *)
(*                 twice,                                                   *)
(*   "unguarded"   Q /\ A as A.                                             *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Mode, Cut, VarsAll, Guard   \* VarsAll: v is every variable; Guard: the states where Q holds

States == 1..3
Acts == 1..2
Pairs == States \X States
Val(s) == IF VarsAll THEN s ELSE IF s = 3 THEN 1 ELSE 0   \* v, the subscript of <<Next>>_v and <<A>>_v
Q == {p \in Pairs : p[1] < p[2]}           \* the conjunct strengthening Next

VARIABLES rel, done, edges, acts, moves, dup

Succ(s, a) == {t \in States : <<s, t>> \in rel[a]}
Kept(s, a) == {t \in Succ(s, a) : t \notin Cut}

\* Edges as add_edge keeps them: the first action to find a target labels it.
Edges(s) == {<<t, CHOOSE a \in Acts : t \in Kept(s, a) /\ \A b \in Acts : t \in Kept(s, b) => a <= b>> :
              t \in UNION {Kept(s, a) : a \in Acts}}

Init == /\ rel \in [Acts -> SUBSET Pairs]
        /\ done = {}
        /\ edges = [s \in States |-> {}]
        /\ acts = [s \in States |-> {}]
        /\ moves = [s \in States |-> {}]
        /\ dup = [s \in States |-> FALSE]

Expand(s) == /\ s \notin done
             /\ done' = done \cup {s}
             /\ edges' = [edges EXCEPT ![s] = Edges(s)]
             /\ acts' = [acts EXCEPT ![s] = {a \in Acts : Kept(s, a) # {}}]
             /\ moves' = [moves EXCEPT ![s] = {a \in Acts : Kept(s, a) \ {s} # {}}]
             /\ dup' = [dup EXCEPT ![s] = \E t \in States : \E a, b \in Acts : a # b /\ t \in Kept(s, a) /\ t \in Kept(s, b)]
             /\ UNCHANGED rel

Finished == done = States /\ UNCHANGED <<rel, done, edges, acts, moves, dup>>
Next == (\E s \in States : Expand(s)) \/ Finished
Spec == Init /\ [][Next]_<<rel, done, edges, acts, moves, dup>>

(* ENABLED, evaluated: the steps of the actions in A from s, kept in the  *)
(* model or not, with g telling which steps count.                        *)
Eval(s, A, g) == \E a \in A : \E t \in Succ(s, a) : g[s, t]
Any == [s \in States, t \in States |-> TRUE]
Moves == [s \in States, t \in States |-> Val(s) # Val(t)]
Strong == [s \in States, t \in States |-> <<s, t>> \in Q]

Asked == {"next", "action", "angle", "strong", "angle_action", "guarded"}

Truth(s, kind, a) ==
    CASE kind = "next"   -> Eval(s, Acts, Any)
      [] kind = "action" -> Eval(s, {a}, Any)
      [] kind = "angle"  -> Eval(s, Acts, Moves)
      [] kind = "strong" -> Eval(s, Acts, Strong)
      [] kind = "angle_action" -> Eval(s, {a}, Moves)
      [] kind = "guarded" -> s \in Guard /\ Eval(s, {a}, Moves)

\* The answer the edges give; the evaluation, where they may not: a state
\* not expanded, a model with constraints, a conjunct strengthening Next.
FromEdges(s, kind, a) ==
    CASE kind = "next"   -> edges[s] # {}
      [] kind = "action" -> IF Mode = "by_edge" THEN \E e \in edges[s] : e[2] = a ELSE a \in acts[s]
      [] kind = "angle"  -> IF Mode = "stutter" THEN edges[s] # {} ELSE \E e \in edges[s] : Val(s) # Val(e[1])
      [] kind = "strong" -> edges[s] # {}
      [] kind = "angle_action" -> IF Mode = "as_acts" THEN a \in acts[s] ELSE a \in moves[s]
      [] kind = "guarded" -> (s \in Guard \/ Mode = "unguarded") /\ a \in moves[s]

\* The steps the edges can answer for: a state expanded, no constraint, and for
\* <<A>>_v of an action, v the whole state (otherwise it is evaluated).
Answers(s, kind) ==
    /\ (s \in done \/ Mode = "unexpanded") /\ (Cut = {} \/ Mode = "constrained")
    /\ (kind # "strong" \/ Mode = "strengthened")
    /\ (kind \notin {"angle_action", "guarded"} \/ VarsAll \/ Mode = "partial")

Given(s, kind, a) ==
    IF Answers(s, kind) THEN FromEdges(s, kind, a) ELSE Truth(s, kind, a)

Same == \A s \in States, kind \in Asked, a \in Acts : Given(s, kind, a) = Truth(s, kind, a)

(* A step atom <<A>>_v on the step from s to t: evaluated, and from the   *)
(* label of the edge to t, which is the first action that found it: that  *)
(* it is A's, and the step leaves v. Where another action found t too    *)
(* the label hides it, and the atom is evaluated.                         *)
StepTruth(s, t, a) == <<s, t>> \in rel[a] /\ Val(s) # Val(t)
StepGiven(s, e, a) ==
    IF Answers(s, "angle_action") /\ (~dup[s] \/ Mode = "by_label")
    THEN e[2] = a /\ Val(s) # Val(e[1])
    ELSE StepTruth(s, e[1], a)
SameStep == \A s \in done : \A e \in edges[s], a \in Acts : StepGiven(s, e, a) = StepTruth(s, e[1], a)

TypeOK == /\ done \subseteq States /\ \A s \in States : edges[s] \subseteq States \X Acts /\ moves[s] \subseteq acts[s]
====
