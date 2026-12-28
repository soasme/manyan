---- MODULE W2 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Q1 == (Init /\ [][Next]_x) -+-> (LET F(a) == a = 1 IN []<>F(x))
Q2 == (Init /\ [][Next]_x) -+-> []<>(x = 1)
Q3 == (Init /\ [][Next]_x /\ WF_x(Next)) -+-> []<>(x = 0)
Q4 == (Init /\ [][Next]_x) -+-> [](x \in 0..1)
Q5 == (x = 0 /\ [][x' = x]_x) -+-> [](x = 0)
Q6 == (Init /\ [][Next]_x) -+-> (LET c == 1 IN []<>(x = c))
Q7 == (\A i \in 0..1 : [](x \in 0..1)) -+-> []<>(x = 1)
Q8 == (Init /\ [][Next]_x) -+-> (WF_x(Next) => []<>(x = 1))
Q9 == (Init /\ [][Next]_x) -+-> (LET F(a, b) == a ~> b IN F(x = 0, x = 1))
Q10 == (LET F(a) == a = 0 IN F(x) /\ [][Next]_x) -+-> [](x \in 0..1)
Q11 == (Init /\ [][Next]_x) -+-> (CASE x = 0 -> []TRUE [] OTHER -> []TRUE)
Q12 == (Init /\ [][Next]_x) -+-> (LET Lt(F, G) == F ~> G IN Lt(x = 0, x = 1))
====
