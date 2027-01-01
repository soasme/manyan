---- MODULE MapProductOpen ----
\* A map of \X whose product holds Nat, which ref keeps unevaluated: the equality of a set not enumerated is unknown, so open.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Infinite == {{x} \X Nat : x \in {n, 2}} # {}
====
