---- MODULE string_order_modules ----
\* TLC orders strings as SANY first reads them: the modules in the order
\* SANY reads them, with the _TLCTrace TLC adds to every spec.
EXTENDS TLC, Bags
INSTANCE M
ASSUME PrintT({"b", "a", "B", "0", "e", "i", "v", "m", "level", "state", "k"})
====
