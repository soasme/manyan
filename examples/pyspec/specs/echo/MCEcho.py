"""The model of Echo.py, a mesh of three nodes, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/echo/MCEcho.tla
"""

from Echo import *

N1 = {"a", "b", "c"}

I1 = choose(n for n in N1 if True)

R1 = {edge: False if edge[1] == edge[2] else True for edge in product(N1, N1)}

R2 = choose(r for r in functions(product(N1, N1), BOOLEAN)
            if IsConnected(r, N1) and IsSymmetric(r, N1) and IsIrreflexive(r, N1))


def TestSpec():
    return PrintT(R) and Spec()
