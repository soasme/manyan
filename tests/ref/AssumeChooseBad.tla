---- MODULE AssumeChooseBad ----
\* The Bad twin of AssumeChoose: the last claim is FALSE (CHOOSE finds 3), and is proved so.
EXTENDS Naturals
Pick(S) == CHOOSE x \in {4} : x \in S
ASSUME Pick(Nat) = 4
ASSUME Pick(1..4) = 4
ASSUME (CHOOSE x \in 1..5 : x * x = 9) = 4
====
