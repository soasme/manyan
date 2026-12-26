---- MODULE view_initial_post ----
\* -view: the initial state an error was met with is the view's value, as TLC prints it (#796).
\* options: -view -deadlock
EXTENDS Integers
VARIABLE x, y
Init == x = 0 /\ y = 1
Next == UNCHANGED <<x, y>>
Inv == x > 0
Post == FALSE
View == <<x, FALSE>>
====
INIT Init
NEXT Next
INVARIANT Inv
VIEW View
POSTCONDITION Post
