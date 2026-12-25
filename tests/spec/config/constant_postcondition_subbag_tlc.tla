---- MODULE constant_postcondition_subbag_tlc ----
\* TLC's bound on the level of SubBag, which it defines in TLA+, takes the x
\* it binds for VARIABLE x: Post is checked, and false. (soasme/manyan#310)
EXTENDS Naturals, Bags
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Post == SubBag(<<>>) = {}
====
INIT Init
NEXT Next
POSTCONDITION Post
