---- MODULE cut_later_state_error ----
\* semantics: ENABLED FALSE is FALSE in the initial state, so Q is violated
\* whatever the later states hold. TLC: cut_later_state_error_tlc.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x < 2 /\ x' = x + 1]_x
Q == TRUE => [](ENABLED (CASE x < 1 -> FALSE))
====
SPECIFICATION Spec
PROPERTY Q
