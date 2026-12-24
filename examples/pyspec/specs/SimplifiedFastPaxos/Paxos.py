"""Paxos without explicit leaders or learners (SimplifiedFastPaxos) of tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SimplifiedFastPaxos/Paxos.tla
"""

from TLC import Permutations
from Naturals import *
from FiniteSets import *
from Integers import *

any_ = Constant()
none = Constant()
Replicas = Constant()
Values = Constant()
Ballots = Constant()
Quorums = Constant()

messages = Variable()  # all messages sent
decision = Variable()  # the decided value
maxBallot = Variable()  # the maximum ballot an acceptor has seen
maxVBallot = Variable()  # the maximum ballot an acceptor has accepted
maxValue = Variable()  # the maximum value an acceptor has accepted

P1aMessage = records(type={"P1a"}, ballot=Ballots.difference({0}))
# (maxVBallot = 0) <=> (maxValue = none)
P1bMessage = records(type={"P1b"}, ballot=Ballots, acceptor=Replicas, maxVBallot=Ballots,
                     maxValue=Values | {none})
P2aMessage = records(type={"P2a"}, ballot=Ballots, value=Values | {any_})
P2bMessage = records(type={"P2b"}, ballot=Ballots, acceptor=Replicas, value=Values)
Message = P1aMessage | P1bMessage | P2aMessage | P2bMessage

assume(IsFiniteSet(Replicas)
       and any_ not in Values | {none}
       and none not in Values | {any_}
       and Ballots.issubset(Nat) and 0 in Ballots
       and all(q.issubset(Replicas) for q in Quorums)
       and all(Cardinality(Replicas) // 2 < Cardinality(q) for q in Quorums)
       and all(q & r != set() for q in Quorums for r in Quorums))

p1aMessages = {m for m in messages if m.type == "P1a"}
p1bMessages = {m for m in messages if m.type == "P1b"}
p2aMessages = {m for m in messages if m.type == "P2a"}
p2bMessages = {m for m in messages if m.type == "P2b"}


def ForcedValue(M):
    return choose(m for m in M if all(n.maxVBallot <= m.maxVBallot for n in M)).maxValue


def SendMessage(m):
    return messages_next == messages | {m}


# Phase 1a: a proposer prepares a ballot
def PaxosPrepare():
    return (unchanged(decision, maxBallot, maxVBallot, maxValue)
            and any(SendMessage({"type": "P1a", "ballot": b}) for b in Ballots.difference({0})))


# Phase 1b: an acceptor promises to ignore lower ballots
def PaxosPromise():
    return (unchanged(decision, maxVBallot, maxValue)
            and any(maxBallot[a] < m.ballot
                    and maxBallot_next == {**maxBallot, a: m.ballot}
                    and SendMessage({"type": "P1b",
                                     "ballot": m.ballot,
                                     "acceptor": a,
                                     "maxVBallot": maxVBallot[a],
                                     "maxValue": maxValue[a]})
                    for a in Replicas for m in p1aMessages))


# Phase 2a: with promises from a quorum, a proposer asks for a value
def PaxosAccept():
    def of(b, q):
        return {m for m in p1bMessages if m.ballot == b and m.acceptor in q}

    return (unchanged(decision, maxBallot, maxVBallot, maxValue)
            and any(all(not (m.ballot == b) for m in p2aMessages)
                    and all(any(m.acceptor == a for m in of(b, q)) for a in q)
                    and (all(m.maxValue == none for m in of(b, q)) or v == ForcedValue(of(b, q)))
                    and SendMessage({"type": "P2a", "ballot": b, "value": v})
                    for b in Ballots for q in Quorums for v in Values))


# Phase 2b: an acceptor accepts, unless it promised a higher ballot
def PaxosAccepted():
    return (unchanged(decision)
            and any(m.value in Values
                    and maxBallot[a] <= m.ballot
                    and maxBallot_next == {**maxBallot, a: m.ballot}
                    and maxVBallot_next == {**maxVBallot, a: m.ballot}
                    and maxValue_next == {**maxValue, a: m.value}
                    and SendMessage({"type": "P2b", "ballot": m.ballot, "acceptor": a, "value": m.value})
                    for a in Replicas for m in p2aMessages))


def PaxosDecide():
    def of(b, q):
        return {m for m in p2bMessages if m.ballot == b and m.acceptor in q}

    return (unchanged(messages, maxBallot, maxVBallot, maxValue)
            and any(all(any(m.acceptor == a for m in of(b, q)) for a in q)
                    and any(decision_next == m.value for m in of(b, q))
                    for b in Ballots for q in Quorums))


def PaxosTypeOK():
    return (messages.issubset(Message)
            and decision in Values | {none}
            and maxBallot in functions(Replicas, Ballots)
            and maxVBallot in functions(Replicas, Ballots)
            and maxValue in functions(Replicas, Values | {none}))


def PaxosInit():
    return (messages == set()
            and decision == none
            and maxBallot == {r: 0 for r in Replicas}
            and maxVBallot == {r: 0 for r in Replicas}
            and maxValue == {r: none for r in Replicas})


def PaxosNext():
    return PaxosPrepare() or PaxosPromise() or PaxosAccept() or PaxosAccepted() or PaxosDecide()


def PaxosSpec():
    every = (messages, decision, maxBallot, maxVBallot, maxValue)
    return PaxosInit() and always(step(PaxosNext(), every)) and SF(every, PaxosDecide())


# only proposed values can be learnt
def PaxosNontriviality():
    return ((decision == none or any(m.value == decision for m in p2aMessages))
            and all((m.maxValue in Values or 0 == m.maxVBallot)
                    and (m.maxValue == none or 0 < m.maxVBallot) for m in p1bMessages))


# at most one value can be learnt
def PaxosConsistency():
    return always(step(decision == none, (decision,)))


# Paxos is not guaranteed to terminate
PaxosLiveness = False


def PaxosSymmetry():
    return Permutations(Values) | Permutations(Replicas)
