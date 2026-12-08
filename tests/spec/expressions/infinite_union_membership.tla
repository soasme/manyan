---- MODULE infinite_union_membership ----
\* (apalache-bmc-015, apalache-bmc-016) A union with Nat or Int, and the
\* domain of a function over one, keep their infinite part: membership,
\* application and IsFiniteSet answer for it, without enumerating.
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(<<3 \in Nat \union {-1}, -1 \in Nat \union {-1}, -2 \in Nat \cup {-1},
                0 \notin ({f \in {} : TRUE} \union Nat), 7 \in Nat \union DOMAIN [t \in {} |-> 0]>>)
ASSUME PrintT(<<0 \in DOMAIN [i \in Nat |-> 0], -1 \notin DOMAIN [i \in Int |-> 0],
                [a \in Nat |-> a >= 0][4], [a \in Nat |-> TRUE][0]>>)
ASSUME PrintT(<<IsFiniteSet(Nat \union {1}), IsFiniteSet(Int \union Nat),
                IsFiniteSet(DOMAIN [i \in Int |-> 0]), IsFiniteSet(Int \ (0 .. 3))>>)
====
