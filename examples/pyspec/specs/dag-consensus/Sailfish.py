"""The Sailfish consensus protocol on a DAG of blocks, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dag-consensus/Sailfish.tla
"""

from Integers import *
from FiniteSets import *
from Sequences import *

N = Constant()  # the nodes
F = Constant()  # the Byzantine nodes
R = Constant()  # the rounds
IsQuorum = Constant(arity=1)
IsBlocking = Constant(arity=1)
Leader = Constant(arity=1)
GST = Constant()

assume(IsFiniteSet(N))
assume(F.issubset(N))
assume(any(R == range(1, n + 1) for n in R))
assume(GST in Nat)
assume(IsQuorum(N.difference(F)))
assume(all(implies(IsQuorum(Q) and Q.issubset(S), IsQuorum(S)) for Q in subsets(N) for S in subsets(N)))
assume(all(implies(IsQuorum(Q), IsBlocking(Q.difference(F))) for Q in subsets(N)))
assume(all(implies(IsBlocking(B) and IsQuorum(Q), B & Q != set()) for B in subsets(N) for Q in subsets(N)))

instance("BlockDag")

assume(all(Leader(r) in N for r in R))

vs = Variable()  # the vertices of the DAG
es = Variable()  # its edges
round_ = Variable()
log = Variable()

dag = (vs, es)
vars_ = (vs, es, round_, log)
ProcSet = N.difference(F) | F


def NoLeaderVoteQuorum(r, vertices, add):
    NoLeaderVote = {v for v in vertices if LeaderVertex(r - 1) not in Children(dag, v)}
    return IsQuorum({Node(v) for v in NoLeaderVote} | add)


def Init():
    return (vs == {Genesis}
            and es == set()
            and round_ == {self: 0 for self in N.difference(F)}
            and log == {self: () for self in N.difference(F)})


def Deliver(self, r, delivered):
    newV = (self, r)
    return (IsQuorum({Node(v) for v in delivered})
            and implies(r >= GST, N.difference(F).issubset({Node(v) for v in delivered}))
            and round__next == {**round_, self: r}
            and implies(LeaderVertex(r - 1) in delivered,
                        LeaderVertex(r - 2) in Children(dag, LeaderVertex(r - 1))
                        or NoLeaderVoteQuorum(r - 1, delivered, set()))
            and ((LeaderVertex(r - 1) in delivered
                  or NoLeaderVoteQuorum(r, {v for v in vs if Round(v) == r}, {self}))
                 if Leader(r) == self else True)
            and vs_next == vs | {newV}
            and es_next == es | {(newV, pv) for pv in delivered}
            and (Commit(self, r, {pv for pv in delivered if (pv, LeaderVertex(r - 2)) in es_next})
                 if r > 2 else log_next == log))


def Commit(self, r, votesForLeader):
    return (log_next == {**log, self: Linearize(dag, LeaderVertex(r - 2))}
            if IsQuorum({Node(pv) for pv in votesForLeader}) else log_next == log)


def correctNode(self):
    return ((round__next == {**round_, self: 1}
             and vs_next == vs | {(self, 1)}
             and es_next == es | {((self, 1), Genesis)}
             and log_next == log)
            if round_[self] == 0 else
            any(Deliver(self, r, delivered)
                for r in {r for r in R if r > round_[self]}
                for delivered in subsets({v for v in vs if Round(v) == r - 1})))


def Extend(self, r, delivered):
    newV = (self, r)
    return (IsQuorum({Node(v) for v in delivered})
            and ((LeaderVertex(r - 1) in delivered
                  or NoLeaderVoteQuorum(r, {v for v in vs if Round(v) == r}, {self}))
                 if Leader(r) == self else True)
            and vs_next == vs | {newV}
            and es_next == es | {(newV, pv) for pv in delivered})


def Propose(self, r):
    newV = (self, r)
    return (newV not in vs
            and ((vs_next == vs | {newV} and es_next == es | {(newV, Genesis)})
                 if r == 1 else
                 any(Extend(self, r, delivered)
                     for delivered in subsets({v for v in vs if Round(v) == r - 1}))))


def byzantineNode(self):
    return any(Propose(self, r) for r in R) and unchanged(round_, log)


def Next():
    return (any(correctNode(self) for self in N.difference(F))
            or any(byzantineNode(self) for self in F))


def Spec():
    return Init() and always(step(Next(), vars_))


def TypeOK():
    return (all(Node(v) in N and Round(v) in Nat.difference({0})
                and all(Round(c) == Round(v) - 1 for c in Children(dag, v))
                for v in vs.difference({()}))
            and all(e == (e[1], e[2]) and {e[1], e[2]}.issubset(vs) for e in es)
            and all(round_[n] in Nat for n in N.difference(F)))


def Agreement():
    return all(Compatible(log[n1], log[n2]) for n1 in N.difference(F) for n2 in N.difference(F))


def Liveness():
    return all(implies(r >= GST and Leader(r) not in F,
                       all(implies(round_[n] >= r + 2,
                                   any(log[n][i] == LeaderVertex(r) for i in domain(log[n])))
                           for n in N.difference(F)))
               for r in R)
