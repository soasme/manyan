---- MODULE SetArgs ----
\* An operator's parameter bound to a set ref keeps unevaluated: Nat, Int, Nat \ {5}, a LET's or an operator's.
EXTENDS Integers
F(S) == 3 \in S
G(T) == F(T)
Mem(x, S) == x \in S
ASSUME FNat == F(Nat)
ASSUME FInt == F(Int)
ASSUME FNatNot5 == F(Nat \ {5})
ASSUME FLet == LET N == Nat IN F(N)
ASSUME GNat == G(Nat)
ASSUME MemNat == Mem(3, Nat)
====
