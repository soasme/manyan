---- MODULE json_record_names ----
\* options: -allow-io
\* A JSON object is a record, and prints as one whatever its keys, while a
\* function of the same keys made in TLA+ does not (#1004).
EXTENDS Integers, TLC, Json
VARIABLE x
ASSUME PrintT(JsonDeserialize("in.json"))
ASSUME PrintT(ToString(JsonDeserialize("in.json")))
ASSUME PrintT([JsonDeserialize("in.json") EXCEPT !["a-b"] = 5])
ASSUME PrintT([k \in {"a-b", "c"} |-> 1])
Init == x = JsonDeserialize("in.json")
Next == UNCHANGED x
Inv == x.c # 2
====
INIT Init
NEXT Next
INVARIANT Inv
