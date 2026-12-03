---- MODULE is_prefix_null ----
\* IsPrefix of a sequence and a string: TLC's Java has no tuple of the
\* string, and names the local variable as its class file does, which
\* keeps no names.
EXTENDS SequencesExt, TLC
ASSUME PrintT(IsPrefix(<<1>>, "a"))
====
