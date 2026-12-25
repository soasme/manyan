---- MODULE assert_temporal_unfingerprinted ----
\* An Assert that fails where a temporal property's value cannot be fingerprinted: TLC's 255.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
P == []<>(LET S == {{[c1 \in {0} |-> IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2]}} IN IF S = S THEN TRUE ELSE FALSE)
====
INIT Init
NEXT Next
PROPERTY P
