---- MODULE live_error_after_violation ----
\* A successor violates the invariant; TLC's worker still adds the state to
\* its temporal checks, whose ENABLED G[1]' fails there: TLC reports that
\* error as any after the first, only where it was (Worker.run,
\* doNextFailed).
\* options: -dumpTrace json trace.json
EXTENDS Naturals
VARIABLE s
G == [t \in {1} |-> s]
Init == s = 1
Next == s' \in <<{2}, {}>>[s]
Spec == Init /\ [][Next]_s
P == ~(WF_s(G[1]' \in {}))
Inv == s = 1
====
SPECIFICATION Spec
PROPERTY P
INVARIANT Inv
CHECK_DEADLOCK FALSE
