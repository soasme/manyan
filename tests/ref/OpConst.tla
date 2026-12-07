---- MODULE OpConst ----
\* Operators a constant declares, _++_ and Plus(_, _), given in the
\* configuration a definition and an operator of the language.
EXTENDS Naturals
CONSTANT _++_, Plus(_, _)
VARIABLE x
PlusPlus(a, b) == a + b + 1
-. a == a + 100
Init == x = <<1 ++ 2, Plus(1, 2), -1>>
Next == UNCHANGED x
Inv == x = <<4, 3, 101>>
====
