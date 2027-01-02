---- MODULE DepthBound ----
(***************************************************************************)
(* `-length N` on an explicit search, and through `-backend` on a checker  *)
(* that takes TLC's command line: explore the behaviors of at most N       *)
(* steps, report a violation only within them, and say in the summary that *)
(* the search was bounded.                                                 *)
(*                                                                         *)
(* The model is a graph of states, a search in breadth-first order, and    *)
(* what it reports. Manyan's own search takes no step from a state N steps *)
(* from an initial one. For a checker of TLC's family Manyan adds an action*)
(* constraint on TLC's level (1 for an initial state): a step is taken     *)
(* from a state of level L when L < N. TLC checks the invariants of the    *)
(* state a refused step reaches and does not go on from it, so the last    *)
(* states checked are N steps from an initial one, as in Manyan's own      *)
(* search. It does so for N of 1 or more: with N = 0 it would check the    *)
(* states of one step, so Manyan refuses `-length 0` there.                *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Succ,         \* the steps: a function from a state to its successors
          Start,        \* the initial states
          Bad,          \* the states that violate the invariant
          N,            \* -length
          Mode,         \* "engine": Manyan's search; "tlc": a checker given the action constraint
          Offset,       \* 0; 1 is a constraint on L <= N, one step too many
          StopAtN,      \* the search takes no step from a state N steps away
          SaysBounded   \* the summary of a pass says the search was bounded

Nodes == DOMAIN Succ
Max == Cardinality(Nodes)

\* The states at most k steps from an initial one.
R[k \in 0..Max] == IF k = 0 THEN Start ELSE R[k - 1] \cup UNION {Succ[x] : x \in R[k - 1]}
Reach == R[IF N < Max THEN N ELSE Max]

VARIABLES lvl,        \* each state kept to go on from: its steps from an initial one; -1 if none
          expanded,   \* the states whose steps were taken
          checked,    \* the states whose invariant was checked
          verdict,    \* "running", "ok", "violation" or "deadlock"
          said        \* the summary: "none", "bounded" or "complete"

vars == <<lvl, expanded, checked, verdict, said>>

Kept == {n \in Nodes : lvl[n] # -1}
CanStep(s) == Mode = "tlc" \/ ~StopAtN \/ lvl[s] < N
Todo == {s \in Kept \ expanded : CanStep(s)}
Holds(s) == lvl[s] + 1 < N + Offset   \* the action constraint: TLCGet("level") < N

Init == /\ lvl = [n \in Nodes |-> IF n \in Start THEN 0 ELSE -1]
        /\ expanded = {}
        /\ checked = Start
        /\ verdict = IF Start \cap Bad # {} THEN "violation" ELSE "running"
        /\ said = "none"

\* Breadth first: the state of fewest steps first. The steps of a state are taken
\* together; the states a refused step reaches are checked and not kept.
Expand(s) ==
  /\ verdict = "running"
  /\ s \in Todo /\ \A t \in Todo : lvl[s] <= lvl[t]
  /\ LET fresh == Succ[s] \cap {n \in Nodes : lvl[n] = -1}
         kept == IF Mode = "engine" \/ Holds(s) THEN fresh ELSE {}
     IN lvl' = [n \in Nodes |-> IF n \in kept THEN lvl[s] + 1 ELSE lvl[n]]
  /\ expanded' = expanded \cup {s}
  /\ checked' = checked \cup Succ[s]
  /\ verdict' = IF Succ[s] = {} THEN "deadlock" ELSE IF Succ[s] \cap Bad # {} THEN "violation" ELSE "running"
  /\ said' = "none"

Finish == /\ verdict = "running" /\ Todo = {}
          /\ verdict' = "ok"
          /\ said' = IF SaysBounded THEN "bounded" ELSE "complete"
          /\ UNCHANGED <<lvl, expanded, checked>>

Done == verdict # "running" /\ UNCHANGED vars

Next == (\E s \in Nodes : Expand(s)) \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

TypeOK == /\ lvl \in [Nodes -> -1..Max]
          /\ expanded \subseteq Nodes /\ checked \subseteq Nodes
          /\ verdict \in {"running", "ok", "violation", "deadlock"}
          /\ said \in {"none", "bounded", "complete"}

\* Nothing past N steps is checked, so no violation is found past them.
Within == checked \subseteq Reach
\* A violation reported is one the model has within N steps.
Sound == verdict = "violation" => Bad \cap checked # {}
\* A pass is of every behavior within N steps: none of them violates.
Whole == verdict = "ok" => Reach \subseteq checked /\ Bad \cap Reach = {}
\* A pass says the search was bounded.
SaidBounded == verdict = "ok" => said = "bounded"
\* A state the bound stopped at has steps: it is not a deadlock.
NoFalseDeadlock == verdict = "deadlock" => \E n \in checked : Succ[n] = {}

Ends == <>(verdict # "running")

\* Cycle is a counter that wraps at 7: it reaches 5 in 5 steps. Diamond reaches 5 in 4 steps,
\* by two paths that meet at 3.
Cycle == [n \in 0..6 |-> {(n + 1) % 7}]
Diamond == [n \in 0..5 |-> CASE n = 0 -> {1, 2} [] n = 1 -> {3} [] n = 2 -> {3} [] n = 3 -> {4} [] n = 4 -> {5} [] OTHER -> {0}]

====
