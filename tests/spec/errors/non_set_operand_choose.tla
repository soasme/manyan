---- MODULE non_set_operand_choose ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(CHOOSE x \in [2 -> {1}] : TRUE)
====
