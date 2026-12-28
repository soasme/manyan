---- MODULE non_set_operand_union ----
\* UNION of a product of a part that is no set is kept, and fails as it is
\* printed, as TLC (#1160).
EXTENDS Integers, TLC
ASSUME PrintT(UNION ({} \X 2))
ASSUME PrintT(UNION (2 \X {}))
====
