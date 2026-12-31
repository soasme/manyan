---- MODULE lower_recursive_action ----
\* A RECURSIVE operator in an action is the engine's when the action is
\* lowered (MANYAN_LAYOUT=lower, -comp): at each level its \/ branches, as
\* TLC's, and the second branch of Sorted(<<3>>) fails. Lowered as a
\* statement it was inlined without end (#1936). TypeOK gives x a layout.
EXTENDS Integers, Sequences
VARIABLE x
RECURSIVE Sorted(_)
Sorted(s) == Len(s) <= 1 \/ (s[1] <= s[2] /\ Sorted(Tail(s)))
Init == x = 0
Next == Sorted(<<1, 2, 3>>) /\ x = 7 /\ x' = x + 1
TypeOK == x \in 0 .. 10
====
INIT Init
NEXT Next
INVARIANT TypeOK
