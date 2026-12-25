"""The voting algorithm that implements Consensus, without its proofs, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byzpaxos/VoteProof.tla
"""

from Integers import *
from FiniteSets import *

Value = Constant()
Acceptor = Constant()
Quorum = Constant()
assume(all(Q.issubset(Acceptor) for Q in Quorum) and all(Q1 & Q2 != set() for Q1 in Quorum for Q2 in Quorum))

Ballot = Nat

votes = Variable()
maxBal = Variable()
vars_ = (votes, maxBal)


def VotedFor(a, b, v):
    return (b, v) in votes[a]


def DidNotVoteIn(a, b):
    return all(not VotedFor(a, b, v) for v in Value)


def SafeAt(b, v):
    # a recursive function, as the original's: TLC splits the disjunctions of an operator
    # in an action into successors of their own, and not those of a function
    SA = {bb: (bb == 0
               or any(all(maxBal[a] >= bb for a in Q)
                      and any(implies(c != -1, SA[c]
                                      and all(all(implies(VotedFor(a, c, w), w == v) for w in Value) for a in Q))
                              and all(DidNotVoteIn(a, d) for d in range(c + 1, bb - 1 + 1) for a in Q)
                              for c in range(-1, bb - 1 + 1))
                      for Q in Quorum))
          for bb in Ballot}
    return SA[b]


ProcSet = Acceptor


def Init():
    return votes == {a: set() for a in Acceptor} and maxBal == {a: -1 for a in Acceptor}


def acceptor(self):
    return any((b > maxBal[self] and maxBal_next == {**maxBal, self: b} and unchanged(votes))
               or any(maxBal[self] <= b
                      and DidNotVoteIn(self, b)
                      and all(all(implies(VotedFor(p, b, w), w == v) for w in Value)
                              for p in Acceptor.difference({self}))
                      and SafeAt(b, v)
                      and votes_next == {**votes, self: votes[self] | {(b, v)}}
                      and maxBal_next == {**maxBal, self: b}
                      for v in Value)
               for b in Ballot)


def Next():
    return any(acceptor(self) for self in Acceptor)


def Spec():
    return Init() and always(step(Next(), vars_))


def TypeOK():
    return (votes in functions(Acceptor, subsets(product(Ballot, Value)))
            and maxBal in functions(Acceptor, Ballot | {-1}))


def ChosenIn(b, v):
    return any(all(VotedFor(a, b, v) for a in Q) for Q in Quorum)


chosen = {v for v in Value if any(ChosenIn(b, v) for b in Ballot)}


def VInv1():
    return all(implies(VotedFor(a, b, v) and VotedFor(a, b, w), v == w)
               for a in Acceptor for b in Ballot for v in Value for w in Value)


def VInv2():
    return all(implies(VotedFor(a, b, v), SafeAt(b, v)) for a in Acceptor for b in Ballot for v in Value)


def VInv3():
    return all(implies(VotedFor(a1, b, v1) and VotedFor(a2, b, v2), v1 == v2)
               for a1 in Acceptor for a2 in Acceptor for b in Ballot for v1 in Value for v2 in Value)


def VInv4():
    return all(implies(maxBal[a] < b, DidNotVoteIn(a, b)) for a in Acceptor for b in Ballot)


def VInv():
    return TypeOK() and VInv2() and VInv3() and VInv4()


def IncreaseMaxBal(self, b):
    return b > maxBal[self] and maxBal_next == {**maxBal, self: b} and unchanged(votes)


def VoteFor(self, b, v):
    return (maxBal[self] <= b
            and DidNotVoteIn(self, b)
            and all(all(implies(VotedFor(p, b, w), w == v) for w in Value) for p in Acceptor.difference({self}))
            and SafeAt(b, v)
            and votes_next == {**votes, self: votes[self] | {(b, v)}}
            and maxBal_next == {**maxBal, self: b})


def BallotAction(self, b):
    return IncreaseMaxBal(self, b) or any(VoteFor(self, b, v) for v in Value)


assume(Acceptor != set())

C = instance("Consensus")


def Refines():
    return C.Spec()


assume(IsFiniteSet(Acceptor))
assume(Value != set())


def LiveAssumption():
    return any(all(WF(vars_, BallotAction(self, b)) for self in Q)
               and always(step(all(implies(c > b, not BallotAction(self, c)) for self in Q for c in Ballot), vars_))
               for Q in Quorum for b in Ballot)


def LiveSpec():
    return Spec() and LiveAssumption()
