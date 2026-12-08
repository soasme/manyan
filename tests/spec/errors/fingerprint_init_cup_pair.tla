---- MODULE fingerprint_init_cup_pair ----
\* (tlc-003) Int \cup Int beside another set: sorting the pair enumerates
\* it, and the error escapes as an unexpected exception. Alone, as {Int \cup
\* Int}, it is an ordinary fingerprint error.
EXTENDS Integers
VARIABLE x
Init == x = {Int \cup Int, {1, 2, 3}}
Next == UNCHANGED x
====
INIT Init
NEXT Next
