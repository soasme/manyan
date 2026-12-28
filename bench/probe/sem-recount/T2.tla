---- MODULE T2 ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = (x + 1) % 3 /\ y' = y
B == y' = (y + 1) % 2 /\ x' = x
Next == A \/ B
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(A) /\ SF_<<x, y>>(B)
Q1 == CASE x = 0 -> []<>(y = 1) [] x # 0 -> []TRUE
Q2 == \A i \in 0..2 : []<>(x = i)
Q3 == \E i \in 0..1 : []<>(y = i)
Q4 == LET N(a, b) == a ~> b IN N(x = 0, x = 1)
Q5 == LET RECURSIVE R(_) R(k) == IF k = 0 THEN []<>(x = 0) ELSE R(k - 1) IN R(2)
Q6 == [](ENABLED A => <>(x # 0))
Q7 == WF_<<x, y>>(A) /\ []<>ENABLED B
Q8 == LET Ap(Op(_)) == Op(x = 1) IN LET F(a) == <>a IN Ap(F)
Q9 == \A i \in {0, 1} : (x = i) ~> (x # i)
Q10 == (WF_<<x, y>>(A) /\ SF_<<x, y>>(B)) => []<>(x = 2)
Q11 == []<>(x = 0) => []<>(x = 1)
Q12 == LET F(a) == WF_<<x, y>>(a) IN F(A) /\ F(B)
Q13 == \A i \in 0..2 : \E j \in 0..1 : []<>(x = i /\ y = j)
Q14 == [](CASE x = 0 -> y \in 0..1 [] OTHER -> TRUE)
Q15 == <>[](x = 0)
Q16 == [][A \/ B]_<<x, y>>
Q17 == LET Z == x IN []<>(Z = 1)
Q18 == (x = 0) ~> (x = 1) /\ []<>(y = 1)
Q19 == \A S \in SUBSET {0, 1} : [](S \subseteq {0, 1})
Q20 == []<>(ENABLED <<A>>_<<x, y>>)
Q21 == WF_x(A)
Q22 == []<><<A>>_x
====
