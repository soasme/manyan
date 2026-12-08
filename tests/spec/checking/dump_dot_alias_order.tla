---- MODULE dump_dot_alias_order ----
\* options: -difftrace -dump dot states
\* -dump dot -difftrace labels a successor through the ALIAS, then the
\* state it follows, to diff against (TLC's DotStateWriter): what the
\* ALIAS prints comes in that order.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Alias == [y |-> x, p |-> PrintT(<<"alias", x>>)]
====
INIT Init
NEXT Next
ALIAS Alias
CHECK_DEADLOCK FALSE
