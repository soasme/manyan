---- MODULE non_set_operand_member_record ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(1 \in [a : 2])
====
