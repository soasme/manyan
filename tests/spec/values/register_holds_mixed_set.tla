---- MODULE register_holds_mixed_set ----
\* TLCSet keeps a set as written, so one holding values TLC cannot compare
\* is stored, and fails only where it is used. (soasme/manyan#399)
EXTENDS Naturals, TLC
VARIABLE turn
Mixed == {FALSE, 8}
ASSUME TLCSet(1, [bag |-> Mixed, n |-> 2]) /\ PrintT(TLCGet(1).n)
ASSUME TLCSet(2, <<Mixed, 1>>) /\ PrintT(TLCGet(2)[2])
Start == turn = 0 /\ TLCSet(3, [bag |-> {FALSE, 8}]) /\ TLCSet(4, {FALSE, 8})
Step == turn' = 1 - turn /\ TLCSet(5, [bag |-> {TRUE, turn}])
====
INIT Start
NEXT Step
