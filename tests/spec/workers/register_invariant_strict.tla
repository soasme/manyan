\* options: -strict -workers 4
\* semantics: a flag one state set, and a count of all of them, read the same
\* whatever the workers' scheduling, where TLC reads its worker 0's share.
\* #1488: with -strict Manyan checks a register-setting invariant itself.
---- MODULE register_invariant_strict ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES x, d
Init == x \in 1..20000 /\ d = 0
Next == d < 3 /\ d' = d + 1 /\ x' = x
Inv == CASE d = 1 -> TLCSet(7, TLCGetOrDefault(7, 0) + 1)
         [] d = 2 /\ x = 12345 -> TLCSet(8, TRUE)
         [] OTHER -> TRUE
Post == /\ TLCGet(7) = 20000 /\ TLCGet(8)
        /\ \A i \in DOMAIN TLCGet("all")[8] : TLCGet("all")[8][i]
====
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Post
CHECK_DEADLOCK FALSE
