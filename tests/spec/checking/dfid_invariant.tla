---- MODULE dfid_invariant ----
\* -dfid: an invariant's trace labels each state "State n: ", as TLC's
\* breadth-first search labels it with its action; the iteration goes on to
\* its end, counting what it generates.
\* options: -dfid 10 -deadlock -workers 1
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>>
Next == Len(s) < 3 /\ \E b \in {0, 1} : s' = Append(s, b)
Inv == s # <<1, 0, 1>>
====
INIT Init
NEXT Next
INVARIANT Inv
