---- MODULE MapProduct ----
\* {e : x \in S} where e is a \X of a set holding x, a set of sets written out by a map (SetsE.map):
\* compared with =, # and {}. Nat inside the product is no set ref writes out (Unevaluated).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
NotEmpty == {{x} \X {1} : x \in {n, 2}} # {}
Written == {{x} \X {1} : x \in {n, 2}} = {{<<n, 1>>}, {<<2, 1>>}}
Other == {{x} \X {1} : x \in {n, 4}} # {{<<n, 1>>}}
Single == {{x} \X {n} : x \in {n}} = {{<<n, n>>}}
Pair == {{x} \X {1, 2} : x \in {n}} = {{<<n, 1>>, <<n, 2>>}}
Sides == {{x} \X {1} : x \in {n}} = {{y} \X {1} : y \in {n}}
Empty == {{x} \X {1} : x \in {}} = {}
====
