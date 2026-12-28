---- MODULE set_member_written_set ----
EXTENDS Naturals, Sequences
\* TLC seeks in a set written in an expression element by element, comparing
\* each for equality, where it has not sorted it (#1459).
VARIABLE box
Init == box = [items |-> <<>>, n |-> 1]
Next == \/ box.n <= 2 /\ box' = [box EXCEPT !.n = @ + 1, !.items = Append(@, box.n)]
        \/ box.n > 2 /\ UNCHANGED box
Typed == box \in [items : Seq({1..2}), n : 0..3]
====
INIT Init
NEXT Next
INVARIANT Typed
