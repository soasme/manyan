---- MODULE Values ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, out
S == {1, 2, 3}
NoVal == CHOOSE v : v \notin S
Twice(n) == n * 2
Apply(Op(_), n) == Op(Op(n))
RECURSIVE Sum(_)
Sum(T) == LET least == CHOOSE y \in T : \A z \in T : y <= z
          IN IF T = {} THEN 0 ELSE least + Sum(T \ {least})
fact[n \in 0..4] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
Locals(a) == LET b == a + 1
                 c(d) == d + b
                 e == c(b)
                 table == [k \in S |-> c(k)]
             IN <<e, table[2]>>
Deep == LET r == [a |-> [b |-> <<1, 2, 3>>], n |-> (<<1, 2>> :> 5) @@ (<<2, 1>> :> 6)]
        IN [r EXCEPT !.a.b[2] = @ * 10 + x, !.n[<<1, 2>>] = @ - x]
Sets == <<S \cup {x, 7}, S \cap {x, 1}, S \ {x}, {1, x} \subseteq S, UNION {{x}, S, {}}, SUBSET {x, 9},
          {n \in S : n > x}, {n * x : n \in S}, {a + b : a \in S, b \in {x, 10}},
          {n * 10 : n \in {n \in S : n # x}}, {p[1] : p \in {<<a, b>> \in S \X {x} : a > b}},
          S \X {x} \X {TRUE}, x..2, x..(x + 1), 1..(x - 1), x..x, Cardinality(S \cup {x}),
          IsFiniteSet(S), x \in Nat, -x \in Int>>
Functions == LET f == [n \in S |-> n + x]
                 g == [a \in S, b \in {x} |-> a * 10 + b]
             IN <<f, DOMAIN f, f[2], g[1, x], g[<<2, x>>], DOMAIN g, [{1, x} -> BOOLEAN],
                  [f EXCEPT ![1] = 100, ![99] = 1], [f EXCEPT ![2] = @ + x], [a : S, b : {x}], [a |-> x, b |-> "s"].a,
                  [a |-> x]["a"], DOMAIN [a |-> x, b |-> 1], <<x, "y", TRUE>>, <<x, 2, 3>>[2], <<x>>, <<>>>>
Logic == <<~(x = 0), x = 1 /\ x # 2, x = 0 \/ x = 2, x = 1 => FALSE, (x = 1) <=> (x # 1),
           x = 0 \/ (x = 1 /\ x = 2), "hi" \in STRING, IF x > 1 THEN "big" ELSE "small",
           CASE x = 0 -> "zero" [] x = 1 -> "one" [] OTHER -> "many", CASE x >= 0 -> x,
           \A n \in S : n > x, \E n \in S : n > x, \A <<a, b>> \in {<<x, x + 1>>} : a < b,
           \A a \in S : \A b \in S : a # b => a + b > x, \E a \in S : a > 1 /\ \E b \in S : b < a /\ a = b + x,
           CHOOSE n \in S : n > x, NoVal>>
Numbers == <<x + 7, x - 7, x * (-3), (x - 7) \div 2, (x - 7) % 3, (x + 1) ^ 3, -x, x < 1, x <= 1, x > 1, x >= 1>>
Operators == LET s == <<x, 2>>
                 plus == SelectSeq(<<1, 2, 3, 4>>, LAMBDA n : n > x)
             IN <<Apply(Twice, x), Apply(LAMBDA n : n + 3, x), Len(s), Head(s), Tail(s), Append(s, 9), s \o plus,
                  SubSeq(<<5, 6, 7, 8>>, 1 + x, 3), s \in Seq({0, 1, 2}), Sum({x, 4, 5}), fact[x + 2], Locals(x), Deep,
                  x :> "a", (x :> "a") @@ (0 :> "b"), ToString(x), Assert(TRUE, "no"),
                  BagCardinality(SetToBag({x}) (+) SetToBag({x, 8})), CopiesIn(x, SetToBag(S)), BagIn(x, SetToBag(S)),
                  BagToSet(SetToBag(S) (-) SetToBag({x})), SetToBag({x}) \sqsubseteq SetToBag(S)>>
Init == x \in 0..2 /\ out = <<Sets, Functions, Logic, Numbers, Operators>>
Next == x' = x /\ UNCHANGED out
====
