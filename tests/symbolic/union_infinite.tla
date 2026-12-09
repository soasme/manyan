---- MODULE union_infinite ----
\* x \in S \cup T, S \cap T and S \ T with S infinite: membership by the
\* operands, the set never enumerated. cnt # 1 fails after a step.
\* options: -length 3
EXTENDS Integers
VARIABLE
    \* @type: Int;
    cnt
Init == cnt \in {-1, 0}
Next == cnt' = cnt + 1
Holds == /\ cnt \in Nat \union {-1}
         /\ cnt \notin (Int \ Nat) \ {-1}
         /\ cnt \in Int \cap (Nat \cup {-1})
Fails == cnt \in Nat \union {-1} /\ cnt # 1
====
INIT Init
NEXT Next
INVARIANT Holds Fails
