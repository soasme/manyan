---- MODULE non_set_operand_equal ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(({1} \X 2) = {})
====
