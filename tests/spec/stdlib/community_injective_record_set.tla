---- MODULE community_injective_record_set ----
\* TLC's IsInjective takes a set of records as the function from each field
\* to its set: whether those sets differ. (#827; -strict has
\* strict_injective_record_set)
EXTENDS Naturals, TLC, Functions
ASSUME PrintT(<<IsInjective([p : {1}, q : {2}]), IsInjective([p : {1, 1}, q : {1}]), IsInjective([p : Nat, q : Int])>>)
ASSUME LET r == [p : {1, 2}, q : 1..2] IN PrintT(IsInjective(r))
\* a field whose set is no set, as TLC, which builds the record set all the same
ASSUME PrintT(<<IsInjective([p : 1, q : 2]), IsInjective([p : 1, q : 1])>>)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
