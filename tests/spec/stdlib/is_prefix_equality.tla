---- MODULE is_prefix_equality ----
\* IsPrefix compares the elements as TLC's Java does, by equals, which
\* fails for an integer and a string.
EXTENDS SequencesExt, TLC
ASSUME PrintT(IsPrefix(<<1>>, <<"a">>))
====
