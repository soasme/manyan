\* options: -workers 4
\* #1488: a successor of several states is counted once, also where a state
\* reaching it is expanded again by the search, as a Print in an invariant
\* and an action's register write make it.
---- MODULE register_invariant_shared ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES x, d
Init == x \in 1..3000 /\ d = 0
Next == /\ d < 4 /\ d' = d + 1
        /\ x' \in {x, (x % 3000) + 1, ((x + 1) % 3000) + 1}
        /\ x % 700 # 3 \/ TLCSet(9, TLCGetOrDefault(9, 0) + 1)
Count == d = 0 \/ TLCSet(7, TLCGetOrDefault(7, 0) + 1)
Loud == d = 0 \/ x % 500 # 0 \/ PrintT(<<"loud", d>>)
Sum(s) == LET R[i \in 0..Len(s)] == IF i = 0 THEN 0 ELSE R[i - 1] + s[i] IN R[Len(s)]
Post == LET a == TLCGet("all") IN Sum(a[7]) = 12000 /\ Sum(a[9]) = 60
====
INIT Init
NEXT Next
INVARIANT Count
INVARIANT Loud
POSTCONDITION Post
CHECK_DEADLOCK FALSE
