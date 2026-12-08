---- MODULE cup_fcnset_empty_range ----
\* [D -> {}] \cup T over an infinite D is T: TLC enumerates the empty
\* function set without enumerating D (manyan-020).
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == \/ x' \in [STRING -> {}] \union {1}
        \/ x' \in [Seq({1}) -> {}] \union {2}
        \/ x' \in [Nat -> {}]
====
INIT Init
NEXT Next
