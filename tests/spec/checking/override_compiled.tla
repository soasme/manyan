---- MODULE override_compiled ----
\* Definitions the configuration overrides with values, of the spec's
\* module and, by [M], of an instance's, are those values where actions
\* and invariants read them, of state level as of constant level.
EXTENDS Naturals
VARIABLES x, y
Limit == x + 10
Cap == 1
I == INSTANCE OverInner
Init == x = 0 /\ y = 0
Next == \/ x < Limit /\ x < Cap /\ x' = x + 1 /\ UNCHANGED y
        \/ I!Step /\ UNCHANGED x
Inv == x <= Cap /\ y <= I!Bound /\ Limit = 2
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANTS
  Cap = 3
  Limit = 2
  Bound = [OverInner] 4
