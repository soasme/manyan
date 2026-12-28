---- MODULE non_set_operand_domain ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(DOMAIN [x \in ({1} \X 2) |-> 1])
====
