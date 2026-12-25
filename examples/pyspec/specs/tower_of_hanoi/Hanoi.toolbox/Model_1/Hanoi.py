"""The towers of Hanoi, each tower a number, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/tower_of_hanoi/Hanoi.toolbox/Model_1/Hanoi.tla
"""

from Naturals import *
from Bits import *
from FiniteSets import *
from TLC import *

D = Constant()
N = Constant()
towers = Variable()
vars_ = (towers,)


def PowerOfTwo(i):
    return BitAnd(i, i - 1) == 0


def SetOfPowerOfTwo(n):
    return {x for x in range(1, 2 ** n - 1 + 1) if PowerOfTwo(x)}


def Sum(f):
    DSum = {S: 0 if S == set() else
            f[choose(e for e in S)] + DSum[S.difference({choose(e for e in S)})]
            for S in subsets(domain(f))}
    return DSum[domain(f)]


def Inv():
    return Sum(towers) == 2 ** D - 1


def TypeOK():
    return all(towers[i] in Nat and towers[i] < 2 ** D for i in domain(towers))


def Init():
    return towers == {i: 2 ** D - 1 if i == 1 else 0 for i in range(1, N + 1)}


def IsEmptyTower(tower):
    return tower == 0


def IsOnTower(tower, disk):
    return BitAnd(tower, disk) == disk


def IsSmallestDisk(tower, disk):
    return IsOnTower(tower, disk) and BitAnd(tower, disk - 1) == 0


def CanMoveOff(tower, disk):
    return IsOnTower(tower, disk) and IsSmallestDisk(tower, disk)


def CanMoveTo(tower, disk):
    return BitAnd(tower, disk - 1) == 0 or IsEmptyTower(tower)


def Move(from_, to, disk):
    return (CanMoveOff(towers[from_], disk)
            and CanMoveTo(towers[to], disk)
            and towers_next == {**towers, from_: towers[from_] - disk, to: towers[to] + disk})


def Next():
    return any(any(idx1 != idx2 and Move(idx1, idx2, d) for idx1 in domain(towers) for idx2 in domain(towers))
               for d in SetOfPowerOfTwo(D))


def Spec():
    return Init() and always(step(Next(), vars_))


def NotSolved():
    return towers[N] != 2 ** D - 1
