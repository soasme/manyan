---- MODULE non_set_operand_set_of ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT({(2 \X {}), {}})
====
