---- MODULE ChooseLet ----
\* An unbounded CHOOSE named by a definition or a LET is equal to itself too, and TRUE or FALSE with it
\* decides `\/`, `/\` and `=>` (a side that decides, decides).
VARIABLE n
C == CHOOSE x : TRUE
F(a) == CHOOSE x : x # a
Init == n = 0
Next == n' = n
Def == C = C /\ F(n) = F(n) /\ ~(C # C)
Let == LET c == CHOOSE x : TRUE IN c = c
LetOp == LET f(a) == (CHOOSE x : x # a) IN f(n) = f(n)
LetNest == LET a == CHOOSE x : TRUE IN LET b == a IN b = b
OrTrue == (CHOOSE x : TRUE) \in BOOLEAN \/ TRUE
TrueOr == TRUE \/ (CHOOSE x : TRUE) = 1
AndFalse == ~(((CHOOSE x : TRUE) = 1) /\ FALSE)
FalseAnd == ~(FALSE /\ (CHOOSE x : TRUE) = 1)
ImpTrue == ((CHOOSE x : TRUE) = 1) => TRUE
FalseImp == FALSE => (CHOOSE x : TRUE) = 1
ASSUME LET c == CHOOSE x : TRUE IN c = c
====
