---- MODULE huge_interval_itself ----
\* TLC counts an interval to say it equals itself, inside sets and tuples
\* too (#854).
EXTENDS Integers
VARIABLE v
I == v = 0
N == UNCHANGED v
P == LET all == {<<7, 0..2147483647>>, <<9, {}>>} IN all = all
====
INIT I
NEXT N
INVARIANT P
CHECK_DEADLOCK FALSE
