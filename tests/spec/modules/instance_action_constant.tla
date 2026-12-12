---- MODULE instance_action_constant ----
\* An invariant through an instance whose operator constant the
\* configuration replaces by an action, which the invariant does not use:
\* checked on each state as any other.
VARIABLE x, seen
CONSTANT Record(_, _)
RecordImpl(a, s) == seen' = s \cup {a}
N == INSTANCE Ledger
Init == N!Init
Next == N!Next
Small == N!Small
====
CONSTANT Record <- RecordImpl
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
