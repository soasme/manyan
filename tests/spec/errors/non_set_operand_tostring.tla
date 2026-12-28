---- MODULE non_set_operand_tostring ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(ToString([a : 2]))
====
