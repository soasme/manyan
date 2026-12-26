\* options: -dfid 100 -workers 1
\* semantics: a _POSSIBLE predicate witnessed passes under -dfid; TLC crashes, in TLCExt's tlcGetOrDefault.
---- MODULE possible_dfid ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Big == x = 3
====
INIT Init
NEXT Next
_POSSIBLE Big
CHECK_DEADLOCK FALSE
