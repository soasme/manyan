---- MODULE SetArgsBad ----
\* The Bad twin of SetArgs: -1 is no natural, so F(Nat) is FALSE and is never proved.
EXTENDS Integers
F(S) == -1 \in S
G(T) == F(T)
ASSUME FNat == F(Nat)
ASSUME FInt == F(Int)
ASSUME GNat == G(Nat)
====
