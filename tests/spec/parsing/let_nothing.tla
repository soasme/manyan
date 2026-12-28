---- MODULE let_nothing ----
\* A LET holds at least one definition: with none it does not parse.
VARIABLE lamp
Off == lamp = LET IN 0
Stay == UNCHANGED lamp
====
INIT Off
NEXT Stay
