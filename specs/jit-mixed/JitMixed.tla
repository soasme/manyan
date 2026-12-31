---- MODULE JitMixed ----
(***************************************************************************)
(* -jit expands a state by each action in turn. An action that lowers runs  *)
(* as code: the code fills a buffer of the successors, and they are then   *)
(* emitted; an action that does not lower, or whose code gives up (an      *)
(* error, a value outside a layout: ly_fail), is run by the engine from    *)
(* the state, as if the code had not run. Before this spec one action that  *)
(* did not lower sent the whole model to the engine; now the others run as *)
(* code, and the engine runs this one on the state decoded.                *)
(*                                                                          *)
(* An action's successors are Succ[a], in the engine's order. The engine    *)
(* emits them one by one, and if Err[a] = k raises its error after the      *)
(* first k; Err[a] = -1 is no error. It stops at the first error.          *)
(*                                                                          *)
(* Guarantees: the successors emitted, in order, are the engine's, at every *)
(* step (a prefix of what it emits) and at the end; the error reported is   *)
(* the engine's first. Hunt chooses the code: "none", as built; "error"    *)
(* (code that reports its own error, losing the successors the engine       *)
(* emits before it); "partial" (a code that gives up leaves its first       *)
(* successor emitted, and the engine emits it again); "order" (the lowered  *)
(* actions run first, then the engine's).                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS NA,     \* the actions
          Vals,   \* the successors an action may have
          MaxLen, \* the most successors of an action
          Hunt    \* "none", as built, or "error", "partial", "order"

VARIABLES Succ,   \* each action's successors from the state, in order
          Err,    \* each action's error: after how many successors, -1 for none
          Lowered,\* the actions that lower
          todo,   \* the actions not yet run
          out,    \* the successors emitted
          err,    \* the action whose error was reported, 0 none
          ran     \* actions run as code, to its end
vars == <<Succ, Err, Lowered, todo, out, err, ran>>

NoErr == -1
Seqs == UNION {[1..k -> Vals] : k \in 0..MaxLen}
Seqs2 == UNION {[1..k -> Vals] : k \in 0..(NA * MaxLen)}
Acts == 1..NA

\* What the engine emits of action a, whole or up to its error.
Emits(a) == IF Err[a] = NoErr THEN Succ[a] ELSE SubSeq(Succ[a], 1, Err[a])

\* The engine's emitted successors of the actions up to n, and its first error.
RECURSIVE Ref(_)
Ref(n) == IF n = 0 THEN <<>> ELSE IF \E a \in 1..(n - 1) : Err[a] # NoErr THEN Ref(n - 1) ELSE Ref(n - 1) \o Emits(n)
RefErr == IF \E a \in Acts : Err[a] # NoErr THEN CHOOSE a \in Acts : Err[a] # NoErr /\ \A b \in 1..(a - 1) : Err[b] = NoErr ELSE 0

TypeOK == /\ Succ \in [Acts -> Seqs]
          /\ Err \in [Acts -> -1..MaxLen]
          /\ \A a \in Acts : Err[a] <= Len(Succ[a])
          /\ Lowered \subseteq Acts /\ todo \subseteq Acts /\ out \in Seqs2 /\ err \in 0..NA /\ ran \subseteq Acts

Init == /\ Succ \in [Acts -> Seqs]
        /\ Err \in [Acts -> -1..MaxLen]
        /\ \A a \in Acts : Err[a] <= Len(Succ[a])
        /\ Lowered \in SUBSET Acts
        /\ todo = Acts /\ out = <<>> /\ err = 0 /\ ran = {}

Min(S) == CHOOSE a \in S : \A b \in S : a <= b

\* The next action: in the engine's order, or with "order" the lowered ones first.
Next1 == IF Hunt = "order" /\ todo \cap Lowered # {} THEN Min(todo \cap Lowered) ELSE Min(todo)

\* The engine runs a: its successors, and its error, which ends the state.
Engine(a) == /\ out' = out \o Emits(a)
             /\ IF Err[a] = NoErr THEN /\ todo' = todo \ {a} /\ err' = err
                ELSE /\ todo' = {} /\ err' = a
             /\ UNCHANGED <<Succ, Err, Lowered, ran>>

\* The code runs to its end: its successors, in a buffer, then emitted.
Code(a) == /\ Err[a] = NoErr
           /\ out' = out \o Succ[a] /\ todo' = todo \ {a} /\ ran' = ran \cup {a}
           /\ UNCHANGED <<Succ, Err, Lowered, err>>

\* The code gives up, at an error or anywhere: nothing it made is kept, and the engine runs a.
GiveUp(a) == IF Hunt = "partial" /\ Succ[a] # <<>>
             THEN /\ out' = out \o <<Head(Succ[a])>> \o Emits(a)
                  /\ IF Err[a] = NoErr THEN todo' = todo \ {a} /\ err' = err ELSE todo' = {} /\ err' = a
                  /\ UNCHANGED <<Succ, Err, Lowered, ran>>
             ELSE Engine(a)

\* The "error" code reports its own error, with the successors it made before it.
OwnError(a) == /\ Err[a] # NoErr
               /\ out' = out \o SubSeq(Succ[a], 1, 0) /\ todo' = {} /\ err' = a
               /\ UNCHANGED <<Succ, Err, Lowered, ran>>

Step == /\ todo # {}
        /\ LET a == Next1 IN
           IF a \in Lowered THEN Code(a) \/ GiveUp(a) \/ (Hunt = "error" /\ OwnError(a))
           ELSE Engine(a)

Done == todo = {}
Next == Step \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars

\* What is emitted is the engine's, so far.
Prefix == Len(out) <= Len(Ref(NA)) /\ out = SubSeq(Ref(NA), 1, Len(out))
\* At the end, all of it, and the engine's first error.
Same == Done => out = Ref(NA) /\ err = RefErr
\* Hunts of the spec itself: an action runs as code, to its end; a mixed run (one as code, one by the engine) ends.
NeverCode == ran = {}
NeverMixed == ~(Done /\ ran # {} /\ ran # Acts /\ err = 0)
====
