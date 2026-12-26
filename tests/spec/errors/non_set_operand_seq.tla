---- MODULE non_set_operand_seq ----
\* A set of an operand that is no set, asked for its elements (#1129).
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(Seq([a : 2]))
====
