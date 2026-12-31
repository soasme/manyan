\* After a value of the first initial state cannot be fingerprinted, TLC goes
\* on enumerating Init, its call stack growing: the field names and the clause
\* `!.a = @` of an EXCEPT are in it as TLC has them (#223).
---- MODULE init_except_positions ----
EXTENDS Integers
VARIABLES x, y
Init ==
    /\ x \in {1, 2}
    /\ y = [[a |-> [k \in {1, 2} |-> 0]] EXCEPT !.a = @].a
Next == UNCHANGED <<x, y>>
C == {1} \subseteq 1
====
INIT Init
NEXT Next
CONSTRAINT C
