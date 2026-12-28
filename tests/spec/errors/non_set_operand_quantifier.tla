---- MODULE non_set_operand_quantifier ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(\A x \in [{1} -> 2] : FALSE)
====
