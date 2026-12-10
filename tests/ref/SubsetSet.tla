---- MODULE SubsetSet ----
\* \subseteq of sets kept unevaluated: a product, a filter of a function set.
EXTENDS Naturals
VARIABLE x
Pairs == {1, 2} \X {"a"}
Zeros == {f \in [{1, 2} -> {0, 1}] : f[1] = 0}
Init == x = {}
Next == x' \subseteq Pairs /\ x' # x
Spec == Init /\ [][Next]_x
Inv == /\ Pairs \subseteq {1, 2} \X {"a", "b"}
       /\ Zeros \subseteq [{1, 2} -> Nat]
       /\ x \subseteq Pairs
Small == Zeros \subseteq {f \in [{1, 2} -> {0, 1}] : f[2] = 0}
====
