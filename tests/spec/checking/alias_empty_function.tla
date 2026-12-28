---- MODULE alias_empty_function ----
\* An ALIAS that is an empty function a variable holds is a record of no
\* field, as TLC's. (#862)
EXTENDS Naturals
VARIABLES cup, saucer
Boot == cup = "full" /\ saucer = [n \in {} |-> n]
Sip == cup' = "empty" /\ UNCHANGED saucer
Fresh == cup = "full"
Shown == saucer
====
INIT Boot
NEXT Sip
INVARIANT Fresh
ALIAS Shown
