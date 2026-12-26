---- MODULE constraint_labeled_constant ----
\* A labeled numeral is no literal: TLC computes it, a non-Boolean
\* constant, before the search, even of no variable (#1031).
B == l :: 3
====
CONSTRAINT B
