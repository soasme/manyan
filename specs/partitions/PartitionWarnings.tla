---- MODULE PartitionWarnings ----
(***************************************************************************)
(* The warnings of a level with -partitions (#1950). A worker expands its *)
(* states and records the warnings its steps make, without printing: they *)
(* go to the coordinator with the level's results, which prints them. A    *)
(* state the worker cannot expand is given back: its records are dropped,  *)
(* and the coordinator expands it and warns itself.                       *)
(*                                                                         *)
(* One process prints each message once: the first message it ever prints  *)
(* has the line naming -nowarning, and that line makes a second form of    *)
(* it, so a first message made twice is printed twice, with the line and   *)
(* without. The coordinator prints by the same rule. A worker cannot know  *)
(* which message the coordinator will print first, so it sends by the same *)
(* rule over what it has recorded: at most two records of a message, both  *)
(* only for its own first.                                                 *)
(*                                                                         *)
(* The design is the constants' first value below; each hunt changes one. *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Send,    \* a worker records a message by the printer's "rule", or "once"
          Relay    \* the coordinator prints what workers record: "yes", or "no"

Msgs == {"a", "b"}
Workers == {1, 2}
\* What expanding one state warns of, in order.
Steps == {<<>>, <<"a">>, <<"b">>}

VARIABLES todo,     \* each worker's states left, each what it warns of
          given,    \* 0 or 1 state of each worker that it gives back, after those
          sent,     \* each worker's records
          keys,     \* what each worker has recorded, as a printer's keys
          out,      \* what the coordinator has printed: <<message, form>>
          made,     \* every warning of every state, as one process makes them
          phase

vars == <<todo, given, sent, keys, out, made, phase>>

\* A printer that has printed the keys K, given message m.
Form(K) == IF K = {} THEN "line" ELSE "bare"
Put(K, m) == K \cup {<<m, Form(K)>>}

RECURSIVE Cat(_)
Cat(q) == IF q = <<>> THEN <<>> ELSE Head(q) \o Cat(Tail(q))

Init == /\ todo \in [Workers -> {<<x, y>> : x \in Steps, y \in Steps}]
        /\ given \in [Workers -> Steps]
        /\ sent = [w \in Workers |-> <<>>] /\ keys = [w \in Workers |-> {}]
        /\ out = {} /\ phase = "expand"
        /\ made = Cat(todo[1]) \o Cat(todo[2]) \o given[1] \o given[2]

\* A worker expands its next state.
Expand(w) ==
  /\ phase = "expand" /\ todo[w] # <<>>
  /\ LET s == Head(todo[w])
         new == s # <<>> /\ IF Send = "rule" THEN <<s[1], Form(keys[w])>> \notin keys[w]
                                             ELSE \A k \in keys[w] : k[1] # s[1]
     IN /\ sent' = [sent EXCEPT ![w] = IF new THEN Append(@, s[1]) ELSE @]
        /\ keys' = [keys EXCEPT ![w] = IF new THEN Put(@, s[1]) ELSE @]
  /\ todo' = [todo EXCEPT ![w] = Tail(@)]
  /\ UNCHANGED <<given, out, made, phase>>

RECURSIVE Print(_, _)
Print(K, q) == IF q = <<>> THEN K ELSE Print(Put(K, Head(q)), Tail(q))

\* The level's end: the workers' records in their order, then the states given back.
Settle ==
  /\ phase = "expand" /\ \A w \in Workers : todo[w] = <<>>
  /\ out' = Print(Print({}, IF Relay = "yes" THEN sent[1] \o sent[2] ELSE <<>>), given[1] \o given[2])
  /\ phase' = "done"
  /\ UNCHANGED <<todo, given, sent, keys, made>>

Next == (\E w \in Workers : Expand(w)) \/ Settle \/ (phase = "done" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

(* Guarantees. Init's `made` holds every warning, so: *)
Made(m) == Cardinality({i \in 1..Len(made) : made[i] = m})
Lined == {k \in out : k[2] = "line"}

\* Every warning one process prints is printed, and no other.
Said == phase = "done" => {k[1] : k \in out} = {m \in Msgs : Made(m) > 0}
\* What one process prints for some order of the states: one message with the
\* line; it again without, if it was made twice; each other one without.
AsOne == (phase = "done" /\ made # <<>>) =>
           \E f \in Msgs : /\ Lined = {<<f, "line">>}
                           /\ (<<f, "bare">> \in out) = (Made(f) >= 2)
                           /\ \A m \in Msgs \ {f} : (<<m, "bare">> \in out) = (Made(m) >= 1)

====
