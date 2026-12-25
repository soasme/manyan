"""Consensus by voting, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/PaxosHowToWinATuringAward/Voting.tla
"""

from Integers import *

Value = Constant()
Acceptor = Constant()
Quorum = Constant()

assume(all(Q.issubset(Acceptor) for Q in Quorum)
       and all(Q1 & Q2 != set() for Q1 in Quorum for Q2 in Quorum))

Ballot = Nat

votes = Variable()
maxBal = Variable()


def TypeOK():
    return (votes in functions(Acceptor, subsets(product(Ballot, Value)))
            and maxBal in functions(Acceptor, Ballot | {-1}))


def VotedFor(a, b, v):
    return (b, v) in votes[a]


def ChosenAt(b, v):
    return any(all(VotedFor(a, b, v) for a in Q) for Q in Quorum)


chosen = {v for v in Value if any(ChosenAt(b, v) for b in Ballot)}


def DidNotVoteAt(a, b):
    return all(not VotedFor(a, b, v) for v in Value)


def CannotVoteAt(a, b):
    return maxBal[a] > b and DidNotVoteAt(a, b)


def NoneOtherChoosableAt(b, v):
    return any(all(VotedFor(a, b, v) or CannotVoteAt(a, b) for a in Q) for Q in Quorum)


def SafeAt(b, v):
    return all(NoneOtherChoosableAt(c, v) for c in range(0, b - 1 + 1))


def VotesSafe():
    return all(implies(VotedFor(a, b, v), SafeAt(b, v)) for a in Acceptor for b in Ballot for v in Value)


def OneVote():
    return all(implies(VotedFor(a, b, v) and VotedFor(a, b, w), v == w)
               for a in Acceptor for b in Ballot for v in Value for w in Value)


def OneValuePerBallot():
    return all(implies(VotedFor(a1, b, v1) and VotedFor(a2, b, v2), v1 == v2)
               for a1 in Acceptor for a2 in Acceptor for b in Ballot for v1 in Value for v2 in Value)


def Safe(Q, b, v, c):
    return (implies(c != -1, any(VotedFor(a, c, v) for a in Q))
            and all(DidNotVoteAt(a, d) for d in range(c + 1, b - 1 + 1) for a in Q))


def ShowsSafeAt(Q, b, v):
    return all(maxBal[a] >= b for a in Q) and any(Safe(Q, b, v, c) for c in range(-1, b - 1 + 1))


def Init():
    return votes == {a: set() for a in Acceptor} and maxBal == {a: -1 for a in Acceptor}


def IncreaseMaxBal(a, b):
    return b > maxBal[a] and maxBal_next == {**maxBal, a: b} and unchanged(votes)


def VoteFor(a, b, v):
    return (maxBal[a] <= b
            and all(vt[1] != b for vt in votes[a])
            and all(all(implies(vt[1] == b, vt[2] == v) for vt in votes[c]) for c in Acceptor.difference({a}))
            and any(ShowsSafeAt(Q, b, v) for Q in Quorum)
            and votes_next == {**votes, a: prior | {(b, v)}}
            and maxBal_next == {**maxBal, a: b})


def Next():
    return any(IncreaseMaxBal(a, b) or any(VoteFor(a, b, v) for v in Value)
               for a in Acceptor for b in Ballot)


def Spec():
    return Init() and always(step(Next(), (votes, maxBal)))


def Inv():
    return TypeOK() and VotesSafe() and OneValuePerBallot()


C = instance("Consensus")
