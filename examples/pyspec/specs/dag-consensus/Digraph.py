"""Directed graphs as a pair of vertices and edges, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dag-consensus/Digraph.tla
"""

def Vertices(digraph):
    return digraph[1]


def Edges(digraph):
    return digraph[2]


def IsDigraph(digraph):
    return (digraph == (Vertices(digraph), Edges(digraph))
            and all(e == (e[1], e[2]) and {e[1], e[2]}.issubset(Vertices(digraph)) for e in Edges(digraph)))


def Children(digraph, v):
    return {c for c in Vertices(digraph) if (v, c) in Edges(digraph)}


def Descendants(dag, vs):
    children = {c for c in Vertices(dag) if any((v, c) in Edges(dag) for v in vs)}
    return set() if vs == set() else children | Descendants(dag, children)


def SubDag(dag, vs):
    vs2 = Descendants(dag, vs) | vs
    es2 = {e for e in Edges(dag) if e[1] in vs2}
    return (vs2, es2)
