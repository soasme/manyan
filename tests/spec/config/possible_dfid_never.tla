\* options: -dfid 100 -workers 1
\* semantics: a _POSSIBLE predicate never witnessed fails under -dfid too; TLC crashes, in TLCExt's tlcGetOrDefault.
---- MODULE possible_dfid_never ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Big == x = 7
====
INIT Init
NEXT Next
_POSSIBLE Big
CHECK_DEADLOCK FALSE
