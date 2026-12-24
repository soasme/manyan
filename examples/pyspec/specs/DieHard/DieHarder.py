"""Die Hard with any jugs and any goal.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DieHard/DieHarder.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

Jug = Constant()
Capacity = Constant()
Goal = Constant()

assume(Capacity in functions(Jug, {n for n in Nat if n > 0}) and Goal in Nat)


def Min(m, n):
    return m if m < n else n


contents = Variable()


def TypeOK():
    return contents in functions(Jug, Nat)


def Init():
    return contents == {j: 0 for j in Jug}


def FillJug(j):
    return contents_next == {**contents, j: Capacity[j]}


def EmptyJug(j):
    return contents_next == {**contents, j: 0}


def JugToJug(j, k):
    amountPoured = Min(contents[j], Capacity[k] - contents[k])
    return contents_next == {**contents, j: prior - amountPoured, k: prior + amountPoured}


def Next():
    return any(FillJug(j) or EmptyJug(j) or any(JugToJug(j, k) for k in Jug.difference({j}))
               for j in Jug)


def Spec():
    return Init() and always(step(Next(), contents))


def NotSolved():
    return all(contents[j] != Goal for j in Jug)
