---- MODULE integers_64 ----
\* options: -integers 64
\* Integers of 64 bits: arithmetic to the bound, and states told apart by
\* their high bits, as 0 and 2^32, whose low 32 bits are the same.
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1, 4294967296, -4294967296, 4294967297, 9223372036854775807, -9223372036854775807 - 1}
Next == UNCHANGED x
ASSUME PrintT(<<2^62, 2^31, (-2)^63, 4294967296 * 2, -4294967297, 9000000000 \div 7, -9000000000 % 7>>)
ASSUME PrintT({4294967296, 0, 4294967296, 4294967295 + 1})
ASSUME PrintT(<<4294967296..4294967298, [i \in 4294967296..4294967297 |-> i - 4294967296]>>)
ASSUME PrintT(3000000000 \in Nat /\ -3000000000 \in Int /\ 3000000000 > 2147483647)
====
INIT Init
NEXT Next
