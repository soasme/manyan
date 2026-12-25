---- MODULE subscript_with_a_literal ----
\* As TLC, warn that a subscript with a literal cannot be determined.
VARIABLE coin
Start == coin = "heads"
Flip == coin' = IF coin = "heads" THEN "tails" ELSE "heads"
Tossing == Start /\ [][Flip]_<<coin, "table">>
====
SPECIFICATION Tossing
