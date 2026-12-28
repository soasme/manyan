\* Json writes a function's keys in order only where all are integers: sets,
\* Booleans, tuples and model values stay as written.
---- MODULE json_keys_as_written ----
EXTENDS Naturals, TLC, Json
CONSTANTS m1, m2
ASSUME PrintT(ToJson(({2} :> 1 @@ {1} :> 2)))
ASSUME PrintT(ToJson((TRUE :> 1 @@ FALSE :> 2)))
ASSUME PrintT(ToJsonObject((<<5, 1>> :> 1 @@ <<0, 2>> :> 2)))
ASSUME PrintT(ToJson((m2 :> 1 @@ m1 :> 2)))
ASSUME PrintT(ToJson([f |-> (7 :> 1 @@ 3 :> 2)]))
====
CONSTANTS
  m1 = m1
  m2 = m2
