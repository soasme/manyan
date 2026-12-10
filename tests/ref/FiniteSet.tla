---- MODULE FiniteSet ----
EXTENDS Naturals, Integers, Sequences, FiniteSets
VARIABLE x
P == {1, 2} \X {"a"}
R == [f : {1, 2, 3}]
Init == x = 0
Next == x < 2 /\ x' = x + 1
Card == Cardinality(P) + Cardinality(R) = 5 + x - x
Fin == IsFiniteSet(P) /\ IsFiniteSet(R)
NatProd == ~IsFiniteSet(Nat \X {x})
IntLess == ~IsFiniteSet(Int \ {x})
Seqs == ~IsFiniteSet(Seq({x}))
Strings == ~IsFiniteSet(STRING \cup {x})
Wrong == IsFiniteSet(Nat \X {x})
====
