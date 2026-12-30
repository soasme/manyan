---- MODULE AssumeChoose ----
\* ASSUME over CHOOSE of a single value, alone and in an operator given a set ref keeps unevaluated.
EXTENDS Naturals
Pick(S) == CHOOSE x \in {4} : x \in S
Only(S) == CHOOSE x \in S : TRUE
ASSUME (CHOOSE x \in {2} : TRUE) = 2
ASSUME (CHOOSE x \in 1..5 : x * x = 9) = 3
ASSUME Pick(Nat) = 4
ASSUME Pick(1..4) # 5
ASSUME Only({7}) \in Nat
====
