\* options: -fp 0 -seed 5
---- MODULE unprimed_after_prime ----
\* An argument's or a LET name's unprimed value is computed once, also when
\* it is used primed in between; each primed use computes it anew, as TLC.
EXTENDS Naturals, TLC
VARIABLE cup
Thrice(x) == <<x, x', x', x>>
Gap(n) == LET seen == <<n, n', n>> IN seen[1] - seen[3]
Start == cup = 4
Pour == /\ cup = 4
        /\ cup' = 5
        /\ PrintT(Thrice(PrintT(<<"argument", cup>>)))
        /\ LET held == PrintT(<<"name", cup>>) IN PrintT(<<held, held', held>>)
        /\ PrintT(Gap(RandomElement(1..900000) + cup) = 0)
====
INIT Start
NEXT Pour
CHECK_DEADLOCK FALSE
