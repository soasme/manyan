---- MODULE T1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P1 == []<>(x = 1)
P2 == <>(x = 1)
Lt(F, G) == F ~> G
P3 == Lt(x = 0, <>(x = 1))
Wf(a) == WF_x(a)
P4 == Wf(Next)
Sf(a) == SF_x(a)
P5 == Sf(Next)
P6 == [](x \in 0..1)
P7 == (x = 0) ~> (x = 1)
P8 == WF_x(Next)
P9 == SF_x(Next)
P10 == [][Next]_x
P11 == [](x = 0)
P12 == LET F(a) == a = 1 IN []<>F(x)
P13 == LET F(a, b) == a = b IN []<>F(x, 1)
P14 == LET c == 1 IN []<>(x = c)
P15 == \A i \in 0..1 : [](x \in 0..1) /\ (x = i) ~> (x \in 0..1)
P16 == Lt(x = 1, <>(x = 0))
P17 == LET L(F, G) == F ~> G IN L(x = 0, x = 1)
P18 == Wf(Next) /\ Sf(Next)
P19 == LET W(a) == WF_x(a) IN W(Next)
P20 == LET S(a) == SF_x(a) IN S(Next)
P21 == Lt(x = 0, x = 1)
P22 == LET Q(G) == [](G) IN Q(x \in 0..1)
P23 == LET Q(G) == <>(G) IN Q(x = 5)
P24 == LET Q(a) == WF_x(a) IN Q(Next) => []<>(x = 1)
====
