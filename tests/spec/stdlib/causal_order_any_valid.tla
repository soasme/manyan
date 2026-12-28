---- MODULE causal_order_any_valid ----
\* VectorClocks' CausalOrder leaves concurrent entries in no given order:
\* TLC's differs with -fp. What holds of every causal order, and how many
\* states a walk through one has, do not depend on it. (#831)
EXTENDS Naturals, Sequences, TLC, VectorClocks
Event(id, who, clock) == [id |-> id, who |-> who, clock |-> clock]
Log == <<Event("pong", "oar", "oar" :> 2 @@ "kite" :> 1), Event("tie", "kite", "kite" :> 2),
         Event("ping", "kite", "kite" :> 1), Event("hum", "oar", "oar" :> 1)>>
Out == CausalOrder(Log, LAMBDA m : m.clock, LAMBDA m : m.who, LAMBDA c : DOMAIN c)
ASSUME IsCausalOrder(Out, LAMBDA m : m.clock)
VARIABLES n, seen
Init == n = 0 /\ seen = {}
Next == n < Len(Out) /\ n' = n + 1 /\ seen' = seen \cup {Out[n + 1].id}
Causes == /\ "tie" \in seen => "ping" \in seen
          /\ "pong" \in seen => {"ping", "hum"} \subseteq seen
====
INIT Init
NEXT Next
INVARIANT Causes
CHECK_DEADLOCK FALSE
