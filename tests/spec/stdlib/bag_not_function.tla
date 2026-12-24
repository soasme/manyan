---- MODULE bag_not_function ----
\* BagIn of a value no function: TLC's error since a121004, which was a
\* NullPointerException before.
EXTENDS Naturals, Bags
ASSUME BagIn(1, {})
====
