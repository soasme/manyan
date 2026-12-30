---- MODULE tlceval_context ----
\* TLC keeps the value of a TLCEval of a constant only where its context
\* binds nothing: no parameter, bound name or LET definition without
\* parameters. A definition without parameters is in its caller's context,
\* a LET's first such one in the LET's.
EXTENDS Naturals, TLC
VARIABLES x, y
L == TLCEval(TLCGet("level"))
M == L
P(a) == L
A == TLCEval(TLCGet("level"))
B == TLCEval(TLCGet("level"))
I(c) == INSTANCE tlceval_context_instance
J == INSTANCE tlceval_context_instance
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = TLCEval(TLCGet("level"))
Kept == <<y, L, M, LET V == TLCEval(TLCGet("level")) + 0 IN V,
          LET F(a) == a V == L IN V,
          LET W == LET V == TLCEval(TLCGet("level")) IN V IN W,
          LET F(a) == a IN TLCEval(TLCGet("level")), J!K>>
Follows == <<P(1), CHOOSE r \in 0..9 : \E q \in {0} : r = A,
             LET V == 1 IN B, LET V == 1  W == TLCEval(TLCGet("level")) IN W,
             [q \in {0} |-> TLCEval(TLCGet("level"))][0], I(1)!K>>
Inv == PrintT(Kept) /\ PrintT(Follows)
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
