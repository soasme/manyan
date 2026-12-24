---- MODULE carriage_return_ends_comment ----
\* A lone carriage return ends a \* comment, in a configuration and in a
\* module: what follows it on the same LF line is read.
EXTENDS Naturals
VARIABLE x
INSTANCE Doubled
Init == x = 0
Next == x = 0 /\ x' = x
====
