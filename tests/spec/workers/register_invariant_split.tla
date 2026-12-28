\* options: -workers 4
\* needs: fork
\* no-coordinator: a coordinator checks a register-setting invariant itself,
\* so it alone counts.
\* #1488: several workers count in a successor's invariant, as TLC's do, not
\* the search alone. This asserts on the schedule: TLC does not promise how
\* many workers take part, though with 60000 successors to check more than one
\* does. A failure prints each worker's count. If it ever flakes, it moves to
\* the stress suite; do not retry it in the gates.
---- MODULE register_invariant_split ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES x, d
Init == x \in 1..20000 /\ d = 0
Next == d < 3 /\ d' = d + 1 /\ x' = x
Inv == d = 0 \/ TLCSet(7, TLCGetOrDefault(7, 0) + 1)
Sum(s) == LET R[i \in 0..Len(s)] == IF i = 0 THEN 0 ELSE R[i - 1] + s[i] IN R[Len(s)]
Post == LET a == TLCGet("all")[7] IN
          \/ Len(a) > 1 /\ Sum(a) = 60000
          \/ PrintT(<<"count per worker", a>>) /\ FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Post
CHECK_DEADLOCK FALSE
