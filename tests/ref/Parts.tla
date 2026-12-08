---- MODULE Parts ----
\* What each step of a subexpression name names: a number, << and >>, :,
\* @ and (), a label, a LET's definition, through an instance too.
EXTENDS Naturals
I(k) == INSTANCE PartsInst WITH K <- k
Apply2(F(_, _), a, b) == F(a, b)
Apply3(F(_, _, _), a, b, c) == F(a, b, c)
Apply4(F(_, _, _, _), a, b, c, d) == F(a, b, c, d)
Op(a) == \A x \in {1, 2}, <<y, z>> \in {<<3, 4>>} :
           lab(x, y, z) :: LET u == a + x
                                d(w) == u + y + z + w
                            IN d(1) > 0 /\ in :: u - x
Both == /\ 1 + 2 = 3
        /\ 4 \in {4, 5}
        /\ TRUE
Branch(n) == IF n > 0 THEN <<n, 0>> ELSE CASE n = 0 -> 10 [] OTHER -> 20
f[n \in 1..3] == n * 10
g[n \in Nat] == IF n = 0 THEN 0 ELSE n + g[n - 1]
Map(q) == {x + q : x \in {1, 2}, y \in {3}}
ASSUME Op(10)!lab(1, 3, 4)!:!d(5) = 10 + 1 + 3 + 4 + 5
ASSUME Op(10)!(1, 3, 4)!d(5) = 23
ASSUME Op(10)!lab(2, 3, 4)!in = 10 /\ Op(10)!lab(2, 3, 4)!1!<<!<<!1 = 1 /\ Op(10)!lab(2, 3, 4)!1!<<!<< = 20
ASSUME Op(10)!1 = {1, 2} /\ Op(10)!2 = {<<3, 4>>}
ASSUME Apply4(Op!lab!in, 10, 1, 3, 4) = 10
ASSUME Both!2!>> = {4, 5} /\ Both!1!<<!>> = 2 /\ Both!3 /\ Both!: /\ Both
ASSUME Branch(3)!3!1!2 = 10 /\ Branch(3)!3!2!2 = 20 /\ Branch(3)!3!1!1 = (3 = 0)
ASSUME Branch(3)!<<!<< = 3 /\ Branch(4)!2 = <<4, 0>>
ASSUME f!1 = 1..3 /\ f!(2) = 20 /\ f!(2)!<< = 2 /\ g!(3)!3!1 = 3
ASSUME Map(5)!1 = {1, 2} /\ Map(5)!2 = {3} /\ Apply3(Map!@, 5, 2, 3) = 7 /\ Map(5)!(1, 3)!>> = 5
ASSUME I(7)!Pair(2)!lab(1) = <<1, 2, 7>> /\ I(7)!Pair(2)!(1)!3 = 7
ASSUME Apply3(I!Pair!@!2, 7, 2, 1) = 2 /\ Apply3(I!Pair!lab, 8, 2, 1)[3] = 8
ASSUME LET F(x) == lab :: {x, 7} G == F(1)!lab!2 IN G = 7 /\ F(2)!1 = 2
ASSUME {LET H == <<y, y + 1>> IN H!2 : y \in {1, 2}} = {2, 3}
====
