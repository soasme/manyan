\* options: -workers 4
\* needs: fork
\* no-coordinator: a coordinator checks a register-setting invariant itself,
\* so it alone counts.
\* #1522: under SYMMETRY, several workers count in a successor's invariant, each
\* state once, though several parents in several batches reach it. It asserts
\* on the schedule, as register_invariant_split.
---- MODULE register_invariant_symmetry ----
EXTENDS Naturals, Sequences, FiniteSets, TLC, TLCExt
CONSTANT P
VARIABLES x, d, p
Sym == Permutations(P)
Init == x \in 0..19999 /\ d = 0 /\ p \in P
Next == d < 3 /\ d' = d + 1 /\ p' \in P /\ \E j \in 0..3 : x' = (x + j * 5000) % 20000
Inv == d = 0 \/ TLCSet(7, TLCGetOrDefault(7, 0) + 1)
Sum(s) == LET R[i \in 0..Len(s)] == IF i = 0 THEN 0 ELSE R[i - 1] + s[i] IN R[Len(s)]
Post == LET a == TLCGet("all")[7] IN
          \/ Len(a) > 1 /\ Sum(a) = 60000
          \/ PrintT(<<"count per worker", a>>) /\ FALSE
====
CONSTANT P = {p1, p2, p3}
SYMMETRY Sym
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Post
CHECK_DEADLOCK FALSE
