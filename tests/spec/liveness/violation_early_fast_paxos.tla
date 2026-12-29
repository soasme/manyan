---- MODULE violation_early_fast_paxos ----
\* tlaplus/Examples' SimplifiedFastPaxos (59fd4c8, MIT) with a property it
\* violates, on fewer replicas: successors are slow to compute, and Manyan
\* reported the violation only after all 1563 states. It is found during
\* the search, with states still queued. (#1307)
\* semantics: TLC checks liveness by the clock, and may find it at other counts, or after the whole search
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
