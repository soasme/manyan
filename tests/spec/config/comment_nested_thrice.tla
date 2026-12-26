---- MODULE comment_nested_thrice ----
\* Block comments in a configuration nest.
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
(* outer (* middle (* inner *) *) still outer *)
INIT Init
NEXT Next
