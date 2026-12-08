---- MODULE dump_invariant_stuttering ----
\* A successor violates the invariant with a temporal property: TLC's
\* worker takes it as an exception, then adds the state it expands to its
\* temporal checks, and -dump writes that state's stuttering step.
\* options: -dump states
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x # 2
P == []<>(x = 0)
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY P
