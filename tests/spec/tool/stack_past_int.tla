---- MODULE stack_past_int ----
\* -stack past int is refused, not cut to its low bits (#1684).
\* options: -stack 4294967296
\* semantics: TLC has no -stack.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
