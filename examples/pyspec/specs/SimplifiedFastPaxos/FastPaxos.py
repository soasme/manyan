"""Simplified Fast Paxos: fast rounds, and classic rounds for collisions, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SimplifiedFastPaxos/FastPaxos.tla
"""

from Paxos import *

FastQuorums = Constant()
FastBallots = Constant()

cValue = Variable()  # the value chosen by the coordinator

ClassicBallots = Ballots.difference(FastBallots)

assume(all(q.issubset(Replicas) for q in FastQuorums)
       and all(q & r != set() for q in FastQuorums for r in FastQuorums)
       and all((3 * Cardinality(Replicas)) // 4 <= Cardinality(q) for q in FastQuorums)
       and all(q & r & s != set() for q in Quorums for r in FastQuorums for s in FastQuorums))


def IsMajorityValue(M, v):
    return Cardinality(M) // 2 < Cardinality({m for m in M if m.value == v})


def FastAny():
    return (unchanged(decision, maxBallot, maxVBallot, maxValue, cValue)
            and any(SendMessage({"type": "P2a", "ballot": f, "value": any_}) for f in FastBallots))


def FastPropose():
    return (unchanged(decision, cValue)
            and any(m.value == any_
                    and maxBallot[a] <= m.ballot
                    and (maxValue[a] == none or maxValue[a] == v)
                    and maxBallot_next == {**maxBallot, a: m.ballot}
                    and maxVBallot_next == {**maxVBallot, a: m.ballot}
                    and maxValue_next == {**maxValue, a: v}
                    and all(not (n.ballot == m.ballot and n.acceptor == a) for n in p2bMessages)
                    and SendMessage({"type": "P2b", "ballot": m.ballot, "acceptor": a, "value": v})
                    for a in Replicas for m in p2aMessages for v in Values))


def Votes(M):
    return {w for w in Values if any(w == m.value for m in M)}


def Decides(q, M):
    return (all(any(m.acceptor == a for m in M) for a in q)
            and any(decision_next == m.value for m in M))


def FastDecides(q, M):
    V = Votes(M)
    return (all(any(m.acceptor == a for m in M) for a in q)
            and 1 == Cardinality(V)
            and any(decision_next == m.value for m in M))


def FastDecide():
    return (unchanged(messages, maxBallot, maxVBallot, maxValue, cValue)
            and any(FastDecides(q, {m for m in p2bMessages if m.ballot == b and m.acceptor in q})
                    for b in FastBallots for q in FastQuorums))


def Resolves(b, q, v, M):
    V = Votes(M)
    return (all(any(m.acceptor == a for m in M) for a in q)
            and 1 < Cardinality(V)  # a collision
            and (IsMajorityValue(M, v) if any(IsMajorityValue(M, w) for w in V) else v in V)
            and SendMessage({"type": "P2a", "ballot": b, "value": v}))


def ClassicAccept():
    return (unchanged(decision, maxBallot, maxVBallot, maxValue)
            and any(f < b
                    and (cValue == none or cValue == v)
                    and cValue_next == v
                    and all(m.ballot != b for m in p2aMessages)
                    and Resolves(b, q, v, {m for m in p2bMessages if m.ballot == f and m.acceptor in q})
                    for b in ClassicBallots for f in FastBallots for q in FastQuorums for v in Values))


def ClassicAccepted():
    return unchanged(cValue) and PaxosAccepted()


def ClassicDecide():
    return (unchanged(messages, maxBallot, maxVBallot, maxValue, cValue)
            and any(Decides(q, {m for m in p2bMessages if m.ballot == b and m.acceptor in q})
                    for b in ClassicBallots for q in Quorums))


def FastTypeOK():
    return PaxosTypeOK() and cValue in Values | {none}


def FastInit():
    return PaxosInit() and cValue == none


def FastNext():
    return FastAny() or FastPropose() or FastDecide() or ClassicAccept() or ClassicAccepted() or ClassicDecide()


vars_ = (messages, decision, maxBallot, maxVBallot, maxValue, cValue)


def FastSpec():
    return (FastInit()
            and always(step(FastNext(), vars_))
            and SF(vars_, FastDecide())
            and SF(vars_, ClassicDecide()))


def FastNontriviality():
    return decision == none or any(m.value == decision and m.ballot in FastBallots for m in p2bMessages)
