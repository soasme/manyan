---- MODULE constant_postcondition_subbag ----
\* semantics: SubBag(<<>>) = {} has no variable, so Post is a constant.
\* TLC: constant_postcondition_subbag_tlc.
\* options: -strict
EXTENDS Naturals, Bags
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Post == SubBag(<<>>) = {}
====
INIT Init
NEXT Next
POSTCONDITION Post
