---- MODULE DropBad ----
\* open: Both
\* A module of a LOCAL INSTANCE (SequenceTheorems', of NaturalsInduction)
\* whose definitions mention none of what it instances, and a module that
\* extends what that instances: read without the instance, each definition once.
EXTENDS DropS, DropQ, DropR, TLAPS
THEOREM Both == Twice(Zero) = 3 /\ Inc(1) = 2 /\ Fact
  BY DEF Twice, Inc, Succ, Zero, Fact
====
