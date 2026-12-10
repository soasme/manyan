---- MODULE set_enum_in_full_set ----
\* As SANY: { a \in S } with no : is an enumeration of a \in S, S going as
\* far as it can, here a label's expression; an expression that is not a
\* name or a tuple of names before \in is parsed as any other.
\* (make fuzz-lint-oracle seed 1215, from constant_lazy_print.)
EXTENDS Naturals
F == {n \in Nat :: n > 2}
G == {<<a>> \in {1} = TRUE, 1}
====
