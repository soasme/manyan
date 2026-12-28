---- MODULE alias_format_no_previous_argument ----
\* _format's %< with no argument before is Java's error, as TLC's. (#862)
VARIABLE lamp
Boot == lamp = "off"
Flick == lamp' = "on"
Dark == lamp = "off"
Shown == [_format |-> "%<s first%n", who |-> "me", state |-> lamp]
====
INIT Boot
NEXT Flick
INVARIANT Dark
ALIAS Shown
