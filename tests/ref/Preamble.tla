Text before a module is not read, even the word MODULE in it.
---- MODULE Preamble ----
VARIABLE x
Init == x = 0
Next == x' = 1 - x
====
