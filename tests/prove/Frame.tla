---- MODULE Frame ----
\* open:
\* The clause `y \in 0..5` is of a variable no action changes: `UNCHANGED y` and
\* the stuttering step give it back from `I`, with no `grind`. `x \in Nat` is
\* not, and has `grind`.
EXTENDS Naturals, TLAPS
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\ y = 3 /\ z = 0
Inc == x' = x + 1 /\ z' = z + x /\ UNCHANGED y
Reset == x' = 0 /\ UNCHANGED <<y, z>>
Next == Inc \/ Reset
Spec == Init /\ [][Next]_vars
Inv == y \in 0..5 /\ z \in Nat /\ x \in Nat
THEOREM Stays == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, Next, Inc, Reset, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
