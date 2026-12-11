---- MODULE equality_record ----
\* A record and a tuple of one length compare as functions, the record's
\* string key with the tuple's integer one, which TLC cannot compare.
EXTENDS TLC
ASSUME PrintT([a |-> 1] = <<1>>)
====
