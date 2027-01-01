---- MODULE violation_early_fast_paxos ----
\* tlaplus/Examples' SimplifiedFastPaxos (59fd4c8, MIT) with a property it
\* violates, on fewer replicas: successors are slow to compute (#1307). Its
\* 1563 states end before the 8192 where a violation the check at 1024 found
\* is reported (#1989), so it is reported once the search ends.
EXTENDS FastPaxos
ScoutP == FastTypeOK ~> ~FastTypeOK
====
CONSTANTS
    any = any
    none = none
    r1 = r1
    r2 = r2
    r3 = r3
    v1 = v1
    v2 = v2
    v3 = v3
    Replicas = {r1, r2, r3}
    Values = {v1, v2, v3}
    Ballots = {0, 1, 2, 3, 4}
    FastBallots = {1}
    Quorums = {{r1, r2}, {r1, r3}, {r2, r3}}
    FastQuorums = {{r1, r2, r3}}

SPECIFICATION FastSpec
INVARIANTS FastTypeOK FastNontriviality
SYMMETRY PaxosSymmetry
PROPERTY ScoutP
