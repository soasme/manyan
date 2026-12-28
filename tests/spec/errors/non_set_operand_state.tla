---- MODULE non_set_operand_state ----
\* Such sets in states, fingerprinted (#1129).
EXTENDS Integers, FiniteSets, TLC
VARIABLE x, y
Init == x = <<{} \X 2, {[{} -> 2]}>> /\ y \in [{} -> 2]
Next == UNCHANGED <<x, y>>
P == PrintT(<<x, y>>) /\ x[1] = {}
====
INIT Init
NEXT Next
INVARIANT P
CHECK_DEADLOCK FALSE
