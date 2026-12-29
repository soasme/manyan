---- MODULE string_low_byte_sets_tlc ----
\* TLC fingerprints a set's elements, and a function's arguments, in their
\* order, the order the strings were first read in: so which states holding
\* them are one, by the low bytes, depends on it. (soasme/manyan#1416)
EXTENDS Naturals, TLC
VARIABLES s, r, n
Str == {"é", "ǩ", "a", "š", "Ā", "😀"}
Init == s = "a" /\ r = [k |-> "a", S |-> {}, f |-> ("é" :> 0)] /\ n = 0
Next == /\ n < 3 /\ n' = n + 1
        /\ \E x, y \in Str : /\ s' = x
                             /\ r' = [r EXCEPT !.k = y, !.S = {x, y}, !.f = (x :> n)]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
