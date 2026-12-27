---- MODULE deadlock_word_case ----
\* CHECK_DEADLOCK takes TRUE or FALSE in capitals only.
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
CHECK_DEADLOCK False
