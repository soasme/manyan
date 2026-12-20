---- MODULE ExtLocal ----
\* What it extends has LOCAL definitions: hidden from it, so it may
\* define its own Helper, and they are proved as written.
EXTENDS ExtLocalLib
VARIABLE x
Helper == 1
ASSUME Pub + Helper = 43
Init == x = Pub
Next == x' = x
Inv == x = 41 + Helper
====
