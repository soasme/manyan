"""A spanning tree on a random graph, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpanningTree/SpanTreeRandom.tla
"""

from Integers import *
from FiniteSets import *
from TLC import *

Nodes = Constant()
Root = Constant()
MaxCardinality = Constant()

Edges = union({{{n, m} for m in RandomElement(subsets(Nodes.difference({n})))} for n in Nodes})

assume(Root in Nodes and MaxCardinality in Nat and MaxCardinality >= Cardinality(Nodes))

mom = Variable()
dist = Variable()
vars_ = (mom, dist)


def Nbrs(n):
    return {m for m in Nodes if {m, n} in Edges}


def TypeOK():
    return (mom in functions(Nodes, Nodes)
            and dist in functions(Nodes, Nat)
            and all(e.issubset(Nodes) and Cardinality(e) == 2 for e in Edges))


def Init():
    return (mom == {n: n for n in Nodes}
            and dist == {n: 0 if n == Root else MaxCardinality for n in Nodes})


def Next():
    return any(any(dist[m] < 1 + dist[n]
                   and any(dist_next == {**dist, n: d} and mom_next == {**mom, n: m}
                           for d in range(dist[m] + 1, dist[n]))
                   for m in Nbrs(n))
               for n in Nodes)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def PostCondition():
    return all((n == Root and dist[n] == 0 and mom[n] == n)
               or (dist[n] == MaxCardinality and mom[n] == n and all(dist[m] == MaxCardinality for m in Nbrs(n)))
               or (dist[n] in range(1, MaxCardinality) and mom[n] in Nbrs(n) and dist[n] == dist[mom[n]] + 1)
               for n in Nodes)


def Safety():
    return always(implies(not enabled(Next()), PostCondition()))


def Liveness():
    return eventually(PostCondition())
