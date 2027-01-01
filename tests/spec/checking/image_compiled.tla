---- MODULE image_compiled ----
\* {f : m \in S} over a subset of records, f a field only some have, its
\* maximum by a recursive function, CHOOSE and S = {}, as -comp lowers
\* them; the field of a record without it, reported.
EXTENDS Integers
VARIABLE msgs
Msg == [kind : {"vote"}, bal : 0..2] \cup [kind : {"ping"}]
Maximum(S) ==
  LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
        ELSE LET n == CHOOSE n \in T : TRUE
                 rmax == Max[T \ {n}]
             IN IF n >= rmax THEN n ELSE rmax
  IN Max[S]
Votes == {m \in msgs : m.kind = "vote"}
Top == Maximum({m.bal : m \in Votes})
Init == msgs = {}
Vote(b) == b > Top /\ msgs' = msgs \cup {[kind |-> "vote", bal |-> b]}
Ping == Votes # {} /\ msgs' = msgs \cup {[kind |-> "ping"]}
Last == (CHOOSE m \in Votes : m.bal = Top).bal = Top /\ UNCHANGED msgs
Broken == \E m \in msgs : m.kind = "ping" /\ {x.bal : x \in msgs} = {} /\ UNCHANGED msgs
Next == (\E b \in 0..2 : Vote(b)) \/ Ping \/ (Votes # {} /\ Last) \/ Broken
TypeOK == msgs \subseteq Msg
====

INIT Init
NEXT Next
INVARIANT TypeOK
