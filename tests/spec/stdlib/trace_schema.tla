---- MODULE trace_schema ----
\* options: -allow-io
\* The rules of docs/standards/trace.md on a file of events: which lines are
\* events, the header, partial states, fields a reader does not know, and the
\* order of events by clock.
EXTENDS Naturals, Sequences, Json, TLC
Lines == ndJsonDeserialize("events.ndjson")
Tagged(t) == SelectSeq(Lines, LAMBDA l : "tag" \in DOMAIN l /\ l.tag = t)
Events == LET Event(l) == l.event IN [i \in DOMAIN Tagged("trace") |-> Event(Tagged("trace")[i])]
ASSUME Len(Lines) = 5 /\ Len(Events) = 3
\* at most one header, and a file without one is of version 0.1
ASSUME Len(Tagged("trace-header")) = 1 /\ Tagged("trace-header")[1].schema = "0.1"
\* every event has a name and a node
ASSUME \A i \in DOMAIN Events : {"name", "nid"} \subseteq DOMAIN Events[i]
\* a variable state does not name is unlogged, not null or unchanged
ASSUME DOMAIN Events[1].state = {"term", "vote"} /\ DOMAIN Events[2].state = {"term"}
\* etcd's fields beside state, and a project's own, are kept and ignored
ASSUME Events[1].role = "StateFollower" /\ Events[3].x.span = "a1"
\* nodes' events are ordered by clock
Merged == SortSeq(Events, LAMBDA a, b : a.clock < b.clock)
ASSUME PrintT([i \in DOMAIN Merged |-> <<Merged[i].nid, Merged[i].name>>])
VARIABLE l
Init == l = 1
Next == l <= Len(Merged) /\ l' = l + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
