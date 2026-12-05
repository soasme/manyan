---- MODULE success ----
\* options: -tool
\* With -tool each message TLC prints is framed with its code and class,
\* for the Toolbox and the VSCode extension: a run without an error, and
\* what Print prints, as a message of its own.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ PrintT(x)
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
