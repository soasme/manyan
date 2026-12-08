---- MODULE equality_interval_strings ----
\* TLC keeps the domain of a tuple as an interval; the other function, over
\* strings, it cannot compare with it: FcnRcdValue.equals names its key.
EXTENDS TLC
ASSUME PrintT([x \in {"a", "b"} |-> 0] = <<0, 1>>)
====
