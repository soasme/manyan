---- MODULE book_values_tlc ----
\* As TLC without -strict.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(<<-7 \div 2, 7 \div 2>>)
ASSUME PrintT(DOMAIN "ab")
====
