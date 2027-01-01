---- MODULE lower_dot_atom ----
\* Records of two shapes, as MCLamportMutex's messages: their set is an
\* atom's universe, and m.type, m.clock read a field of the value;
\* <<>> = q reads only q's length.
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES q, n
Msg == {[type |-> "ack"]} \cup {[type |-> "req", clock |-> c] : c \in 1 .. 2}
Init == q = <<>> /\ n = 0
Next == \/ Len(q) < 2 /\ \E m \in Msg : q' = Append(q, m) /\ n' = n
        \/ ~(<<>> = q) /\ LET m == Head(q) IN
              /\ q' = Tail(q)
              /\ n' = IF m.type = "req" THEN (n + m.clock) % 3 ELSE n
TypeOK == q \in Seq(Msg) /\ n \in 0 .. 2
====

INIT Init
NEXT Next
INVARIANT TypeOK
