---- MODULE fcnset_empty_range ----
\* [D -> {}] is empty for a D that is not, which TLC decides without
\* enumerating D: Nat, STRING, Seq(S); one D whose emptiness TLC must
\* enumerate, as {x \in Nat : P(x)}, it cannot.
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
ASSUME [STRING -> {}] = {}
ASSUME [Nat -> {}] = {} /\ [Int -> {}] \subseteq {}
ASSUME Cardinality([Seq({1}) -> {}]) = 0
ASSUME \A f \in [STRING -> {}] : FALSE
ASSUME IsFiniteSet([Nat -> {}])
ASSUME [{} -> {}] = {<<>>}
ASSUME PrintT([{x \in Nat : x > 2} -> {}] = {})
====
