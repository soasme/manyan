---- MODULE lower_variant_records ----
\* msgs holds records of two shapes, and log is a sequence of them: a layout takes each value of
\* either shape for one atom, as it does the messages of a protocol, so the action lowers.
\* lowered: none given up
EXTENDS Naturals, Sequences
Req == [type |-> "req", n |-> 1]
Ack == [type |-> "ack"]
VARIABLES msgs, log
Init == /\ msgs = {Req, Ack}
        /\ \/ log = <<>>
           \/ log = <<Req, Ack>>
Next == \E m \in msgs : /\ Len(log) < 3
                        /\ log' = Append(log, m)
                        /\ msgs' = msgs \ {m}
Short == Len(log) <= 3
====

INIT Init
NEXT Next
INVARIANT Short
CHECK_DEADLOCK FALSE
