---- MODULE always_eventually_action_or_true ----
\* Negating both properties gives []<><<~Next>>_x \/ []<>TRUE, which TLC
\* checks as one []<> of an action, so its cycle takes a step even where a
\* state could stutter (#468).
\* options: -fp 1
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == x' \in 0..2
Spec == Init /\ [][Next]_x
StepsAreNext == <>[][Next]_x
Never == <>[]FALSE
====
SPECIFICATION Spec
PROPERTY StepsAreNext
PROPERTY Never
