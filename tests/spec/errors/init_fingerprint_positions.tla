\* A value of the first initial state cannot be fingerprinted: TLC goes on
\* enumerating Init as it replays it, its call stack growing with each
\* state after that one (#223).
---- MODULE init_fingerprint_positions ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y, z
Init ==
    /\ x \in {1, 2, 3}
    /\ PrintT(<<"p", x>>)
    /\ y = [k \in {1, 2} |-> x]
    /\ z \in {{1} \X {2}, SUBSET {x}}
C == {1} \subseteq 1
Next == UNCHANGED <<x, y, z>>
====
INIT Init
NEXT Next
CONSTRAINT C
