---- MODULE community_json_key_order ----
\* As TLC, Json writes a record's keys, strings, as they were written, and
\* a function's of other keys in their order. (#828)
EXTENDS TLC, Json, Naturals
ASSUME PrintT(ToJsonObject(1 :> "q" @@ 0 :> "r"))
ASSUME PrintT(ToJson(10 :> 1 @@ 2 :> 2 @@ 1 :> 3))
ASSUME PrintT(ToJson(<<[zeta |-> {(2 :> 1 @@ 0 :> 2)}, alpha |-> [k |-> (1 :> 2 @@ 0 :> 3)]]>>))
ASSUME PrintT(ToJsonObject(("zz" :> 1) @@ ("aa" :> 2)))
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
