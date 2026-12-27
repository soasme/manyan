---- MODULE tlcset_unlisted ----
\* TLCSet keeps a value that cannot be listed, as TLC (#1349).
EXTENDS Integers, Sequences, TLC
ASSUME TLCSet(1, Nat) /\ PrintT(TLCGet(1)) /\ PrintT(3 \in TLCGet(1))
ASSUME TLCSet(2, <<Int, STRING, Seq({1})>>) /\ PrintT(TLCGet(2))
ASSUME TLCSet(3, [a |-> SUBSET (1..40), b |-> {1, 2}]) /\ PrintT(TLCGet(3))
ASSUME PrintT({1, 2} \in TLCGet(3).a)
ASSUME TLCSet(5, SUBSET Nat) /\ PrintT({7} \in TLCGet(5))
VARIABLE x
Init == x = 0 /\ TLCSet(6, Nat)
Next == x < 3 /\ x' = x + 1
Inv == x \in TLCGet(6) /\ TLCGet(2)[3] = Seq({1})
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
