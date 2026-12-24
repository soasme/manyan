---- MODULE view_option_alias ----
\* options: -view
\* With -view, a VIEW and an ALIAS, TLC prints the states as the alias (#217).
EXTENDS Integers
VARIABLE x
A == [a |-> x]
I == x = 0
V == x
Init == x = 0
Next == x' = 1
====
INIT Init
NEXT Next
INVARIANT I
ALIAS A
VIEW V
