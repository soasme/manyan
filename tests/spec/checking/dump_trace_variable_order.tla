\* options: -dumpTrace json trace.json -deadlock
\* TLC lists a state's variables in an order that follows from how many
\* names the module has. The module -dumpTrace adds is not one of them:
\* this spec is just short of the size at which the order changes.
---- MODULE dump_trace_variable_order ----
EXTENDS Naturals
VARIABLES Nodes, Agent, CanCreate
Filler1 == 1
Filler2 == 2
Filler3 == 3
Filler4 == 4
Filler5 == 5
Filler6 == 6
Filler7 == 7
Filler8 == 8
Filler9 == 9
Filler10 == 10
Filler11 == 11
Filler12 == 12
Filler13 == 13
Filler14 == 14
Filler15 == 15
Filler16 == 16
Filler17 == 17
Filler18 == 18
Filler19 == 19
Filler20 == 20
Filler21 == 21
Filler22 == 22
Filler23 == 23
Filler24 == 24
Filler25 == 25
Filler26 == 26
Filler27 == 27
Filler28 == 28
Filler29 == 29
Filler30 == 30
Filler31 == 31
Filler32 == 32
Filler33 == 33
Filler34 == 34
Filler35 == 35
Filler36 == 36
Filler37 == 37
Filler38 == 38
Filler39 == 39
Filler40 == 40
Filler41 == 41
Filler42 == 42
Filler43 == 43
Filler44 == 44
Filler45 == 45
Filler46 == 46
Filler47 == 47
Filler48 == 48
Filler49 == 49
Filler50 == 50
Filler51 == 51
Filler52 == 52
Init == Nodes = 0 /\ Agent = 0 /\ CanCreate = 0
Next == Nodes < 2 /\ Nodes' = Nodes + 1 /\ UNCHANGED <<Agent, CanCreate>>
Small == Nodes < 1
====
INIT Init
NEXT Next
INVARIANT Small
