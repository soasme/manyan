---- MODULE alias_format_previous_argument ----
\* _format's %< is the argument before, as Java's. (#862)
VARIABLE lamp
Boot == lamp = "off"
Flick == lamp' = "on"
Dark == lamp = "off"
Shown == [_format |-> "%2$s %<s %s %s%n", who |-> "me", state |-> lamp]
====
INIT Boot
NEXT Flick
INVARIANT Dark
ALIAS Shown
