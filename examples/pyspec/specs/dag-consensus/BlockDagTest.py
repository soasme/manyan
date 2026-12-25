"""Assumptions that test BlockDag, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dag-consensus/BlockDagTest.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *

N = {1, 2}
R = range(1, 3 + 1)


def Leader(r):
    return case((r == 1, 1), (r == 2, 2), (r == 3, 1))


instance("BlockDag")

assume(R.issubset(Nat.difference({0})))
assume(all(Leader(r) in N for r in R))

v11 = (1, 1)
v21 = (2, 1)
v12 = (1, 2)
v22 = (2, 2)
v13 = (1, 3)
v23 = (2, 3)


def SeqToSet(seq):
    return {seq[i] for i in domain(seq)}


def IsPermutation(seq, s):
    return SeqToSet(seq) == s and Len(seq) == Cardinality(s)


assume(Node(v12) == 1 and Round(v12) == 2)
assume(LeaderVertex(1) == v11 and LeaderVertex(2) == v22 and LeaderVertex(3) == v13)
assume(IsPermutation(OrderSet({v11, v21}), {v11, v21}))

dag1 = ({Genesis, v11, v21, v12, v22, v13, v23},
        {(v11, Genesis), (v21, Genesis), (v12, v21), (v22, v11), (v13, v22), (v13, v21), (v13, v12), (v23, v22)})

assume(PreviousLeader(dag1, 3) == v22)
assume(PreviousLeader(dag1, 2) == v11)
assume(PreviousLeader(dag1, 1) == ())
assume(Linearize(dag1, v13) == concat(concat(((1, 1), (2, 2)), OrderSet({(2, 1), (1, 2)})), ((1, 3),)))
