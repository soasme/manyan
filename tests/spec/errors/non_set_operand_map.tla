---- MODULE non_set_operand_map ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT({x : x \in [2 -> {}]})
====
