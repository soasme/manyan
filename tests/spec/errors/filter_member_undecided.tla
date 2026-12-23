---- MODULE filter_member_undecided ----
\* An EvalException in a set filter's predicate as TLC tests membership in
\* it: TLC cannot decide if the element is in the set (#220).
EXTENDS Integers, Sequences
VARIABLES x
C == {} \in {j \in SUBSET {1} : Tail(<<>>)}
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
INVARIANT C
