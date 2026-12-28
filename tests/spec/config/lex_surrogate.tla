---- MODULE lex_surrogate ----
\* TLC names a character past U+FFFF by its first UTF-16 unit. (#864)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
😀
