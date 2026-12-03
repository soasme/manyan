---- MODULE stack_assume ----
\* A recursion without end in an assumption: TLC's StackOverflowError,
\* with no assumption named, and its status of other errors.
EXTENDS Integers
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE 1 + F(n - 1)
ASSUME F(-1) = 0
====
