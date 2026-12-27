---- MODULE validate_trace_unexplained ----
\* options: -validateTrace trace.ndjson -validateReport report.json
\* No behavior has the trace's first 3 states: 2 is received before it is
\* sent. The behavior printed has the longest prefix of the trace there is.
EXTENDS Naturals, Sequences
VARIABLES q, sent, got
Init == q = <<>> /\ sent = 0 /\ got = {}
Send == Len(q) < 2 /\ q' = Append(q, sent + 1) /\ sent' = sent + 1 /\ UNCHANGED got
Recv == q /= <<>> /\ q' = Tail(q) /\ got' = got \cup {Head(q)} /\ UNCHANGED sent
Next == Send \/ Recv
====
INIT Init
NEXT Next
