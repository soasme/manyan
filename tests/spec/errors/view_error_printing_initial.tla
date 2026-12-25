---- MODULE view_error_printing_initial ----
\* With -view, an initial state whose view fails cannot be printed: TLC throws, exit 255.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
View == <<x, [a |-> 0].zz>>
====
SPECIFICATION Spec
VIEW View
\* options: -view
