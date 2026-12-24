"""Dijkstra's token ring, which stabilizes from any state.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd426/TokenRing.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *
from FiniteSets import *

N = Constant()
M = Constant()

assume(N in Nat.difference({0}))
assume(M in Nat.difference({0}))
assume(N <= M + 1)

Node = range(0, N)
c = Variable()
vars = (c,)


def TypeOK():
    return c in functions(Node, range(0, M))


def Init():
    return c in functions(Node, range(0, M))


def CreateToken():
    return c[0] == c[N - 1] and c_next == {**c, 0: (c[N - 1] + 1) % M}


def PassToken(i):
    return i != 0 and c[i] != c[i - 1] and c_next == {**c, i: c[i - 1]}


def Next():
    return CreateToken() or any(PassToken(i) for i in Node.difference({0}))


def Spec():
    return Init() and always(step(Next(), vars)) and WF(vars, Next())


def UniqueToken():
    return any(all(c[j] == c[0] for j in range(0, i))
               and all(c[j] == (c[0] - 1) % M for j in range(i, N))
               for i in range(0, N + 1))


def Stab():
    return eventually(always(UniqueToken()))


def Alias():
    return {"counter": c, "unique": UniqueToken()}
