"""A DAG of blocks in rounds, and its linearization, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dag-consensus/BlockDag.tla
"""

from FiniteSets import *
from Sequences import *
from Integers import *
from TLC import *
from Utils import *
from Digraph import *

N = Constant()  # the nodes
R = Constant()  # the rounds
Leader = Constant(arity=1)

assume(R.issubset(Nat.difference({0})))
assume(all(Leader(r) in N for r in R))

V = product(N, R)


def Node(v):
    return v[1]


def Round(v):
    return 0 if v == () else v[2]


def LeaderVertex(r):
    return (Leader(r), r) if r > 0 else ()


def IsLeader(v):
    return LeaderVertex(Round(v)) == v


Genesis = ()


def OrderSet(S):
    e = choose(x for x in S if True)
    return () if S == set() else Append(OrderSet(S.difference({e})), e)


def PreviousLeader(dag, r):
    return choose(l for l in Vertices(dag)
                  if IsLeader(l)
                  and Round(l) == Max({Round(l2) for l2 in
                                       {l2 for l2 in Vertices(dag) if IsLeader(l2) and Round(l2) < r}}))


def Linearize(dag, l):
    dagOfL = SubDag(dag, {l})
    prevL = PreviousLeader(dagOfL, Round(l))
    dagOfPrev = SubDag(dag, {prevL})
    remaining = Vertices(dagOfL).difference(Vertices(dagOfPrev))
    return (() if Vertices(dag) == {()} else
            concat(concat(Linearize(dagOfPrev, prevL), OrderSet(remaining.difference({l}))), (l,)))


def Compatible(s1, s2):
    return all(s1[i] == s2[i] for i in range(1, Min({Len(s1), Len(s2)}) + 1))
