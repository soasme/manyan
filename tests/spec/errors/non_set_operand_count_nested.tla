---- MODULE non_set_operand_count_nested ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(Cardinality([{1} -> (2 \X {})]))
====
