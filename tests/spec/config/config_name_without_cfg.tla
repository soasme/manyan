---- MODULE config_name_without_cfg ----
\* -config NAME reads NAME.cfg, as TLC: the extension is added when it is missing.
\* options: -config Other
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
====
