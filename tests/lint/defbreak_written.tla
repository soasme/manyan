---- MODULE defbreak_written ----
\* -|-, SANY's token for where a definition begins, may be written there, and
\* nowhere else.
a -| b == a
-|- v == v
-|- f(x) == x
LOCAL -|- g == 1
T == LET -|- q == 1 IN q
====
