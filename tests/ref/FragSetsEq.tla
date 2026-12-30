---- MODULE FragSetsEq ----
\* `=` and `#` of two `{S1, ..., Sn}` of set expressions (Core.eqSets): ref enumerates each set of sets, keeps a member that
\* is a set it does not enumerate (`SUBSET {n}`) unevaluated, and finds two sets of sets equal when each member of one is
\* equal to a member of the other, as `=` of two sets does (SetsRep.eq, setsRep_eq).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Subset == {SUBSET {n}} = {{{}, {n}}}
FunSet == {[{1} -> {n}]} = {{<<n>>}}
RecordSet == {[a : {n}]} = {{[a |-> n]}}
Product == {{1} \X {2}} = {{<<1, 2>>}}
Apart == {SUBSET {n}} # {{{}}}
Same == {SUBSET {n}, {{}, {n}}} = {SUBSET {n}}
Wrong == {SUBSET {n}} = {{{}, {n + 1}}}
ASSUME {SUBSET {1}} = {{{}, {1}}}
ASSUME {{1} \X {2}} # {{<<1, 2>>}, {}}
====
