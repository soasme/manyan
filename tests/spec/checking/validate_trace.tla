---- MODULE validate_trace ----
\* options: -validateTrace trace.ndjson -validateReport report.json
\* -validateTrace: a behavior of the spec whose states are the trace's,
\* each line naming some variables; an array is a sequence, or a set where
\* the variable is one, and {} any state a step reaches.
EXTENDS Naturals, Sequences
CONSTANT Max
VARIABLES q, sent, got
Init == q = <<>> /\ sent = 0 /\ got = {}
Send == Len(q) < 2 /\ sent < Max /\ q' = Append(q, sent + 1) /\ sent' = sent + 1 /\ UNCHANGED got
Recv == q /= <<>> /\ q' = Tail(q) /\ got' = got \cup {Head(q)} /\ UNCHANGED sent
Next == Send \/ Recv
Inv == sent <= Max
====
CONSTANT Max = 3
INIT Init
NEXT Next
INVARIANT Inv
