---- MODULE lex_unicode_symbol ----
\* SANY's Unicode symbols are tokens: a parse error, not a lexical one. (#864)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
∧ ℕ
