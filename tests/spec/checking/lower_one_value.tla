---- MODULE lower_one_value ----
\* -comp packs each variable by its TypeOK set: a, b, c and d take 16 bits
\* each, a word, and e, of one value, no bits at all, after them: e is
\* written as no word, and the check is the engine's.
EXTENDS Naturals
VARIABLES a, b, c, d, e
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 7
Next == \/ a < 3 /\ a' = a + 1 /\ UNCHANGED <<b, c, d, e>>
        \/ b < 2 /\ b' = b + 1 /\ UNCHANGED <<a, c, d, e>>
        \/ d < 2 /\ d' = d + 1 /\ c' = 65535 - d /\ e' = 7 /\ UNCHANGED <<a, b>>
TypeOK == a \in 0 .. 65535 /\ b \in 0 .. 65535 /\ c \in 0 .. 65535 /\ d \in 0 .. 65535 /\ e \in {7}
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
