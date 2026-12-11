---- MODULE refine_seen ----
\* An action property through an instance whose substitution is computed,
\* checked on each step: violated only by a step to a state a step found
\* before, its substitution kept by its fingerprint.
EXTENDS Naturals
VARIABLES x, y
A == INSTANCE RefMono WITH c <- x + y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ UNCHANGED y
        \/ y < 2 /\ y' = y + 1 /\ UNCHANGED x
        \/ x = 2 /\ y = 2 /\ x' = 1 /\ y' = 0
Prop == [][A!Mono]_<<x, y>>
====
INIT Init
NEXT Next
PROPERTY Prop
