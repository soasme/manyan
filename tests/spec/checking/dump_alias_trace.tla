---- MODULE dump_alias_trace ----
\* -dump dot labels a successor through the ALIAS before TLC has the state
\* in its trace, of no worker yet: Trace fails there, indexing TLC's
\* workers by Short.MAX_VALUE, an _ALIASEvalError in the label.
\* options: -workers 2 -dump dot states
EXTENDS TLC, TLCExt, Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 2
Alias == [x |-> x, n |-> Len(Trace)]
====
INIT Init
NEXT Next
INVARIANT Inv
ALIAS Alias
