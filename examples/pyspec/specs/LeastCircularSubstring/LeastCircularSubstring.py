"""Booth's least rotation of a string, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LeastCircularSubstring/LeastCircularSubstring.tla
"""

from Integers import *
from ZSequences import *

CharacterSet = Constant()
assume(CharacterSet.issubset(Nat))

b = Variable()
n = Variable()
f = Variable()
i = Variable()
j = Variable()
k = Variable()
pc = Variable()
Corpus = ZSeq(CharacterSet)
nil = -1
vars_ = (b, n, f, i, j, k, pc)


def Init():
    return (b in Corpus
            and n == ZLen(b)
            and f == {index: nil for index in range(0, 2 * n + 1)}
            and i == nil
            and j == 1
            and k == 0
            and pc == "L3")


def L3():
    return (pc == "L3"
            and (pc_next == "L5" if j < 2 * n else pc_next == "Done")
            and unchanged(b, n, f, i, j, k))


def L5():
    return (pc == "L5"
            and i_next == f[j - k - 1]
            and pc_next == "L6"
            and unchanged(b, n, f, j, k))


def L6():
    return (pc == "L6"
            and (pc_next == "L7" if b[j % n] != b[(k + i + 1) % n] and i != nil else pc_next == "L10")
            and unchanged(b, n, f, i, j, k))


def L7():
    return (pc == "L7"
            and (pc_next == "L8" if b[j % n] < b[(k + i + 1) % n] else pc_next == "L9")
            and unchanged(b, n, f, i, j, k))


def L8():
    return (pc == "L8"
            and k_next == j - i - 1
            and pc_next == "L9"
            and unchanged(b, n, f, i, j))


def L9():
    return (pc == "L9"
            and i_next == f[i]
            and pc_next == "L6"
            and unchanged(b, n, f, j, k))


def L10():
    return (pc == "L10"
            and (pc_next == "L11" if b[j % n] != b[(k + i + 1) % n] and i == nil else pc_next == "L14")
            and unchanged(b, n, f, i, j, k))


def L11():
    return (pc == "L11"
            and (pc_next == "L12" if b[j % n] < b[(k + i + 1) % n] else pc_next == "L13")
            and unchanged(b, n, f, i, j, k))


def L12():
    return (pc == "L12"
            and k_next == j
            and pc_next == "L13"
            and unchanged(b, n, f, i, j))


def L13():
    return (pc == "L13"
            and f_next == {**f, j - k: nil}
            and pc_next == "LVR"
            and unchanged(b, n, i, j, k))


def L14():
    return (pc == "L14"
            and f_next == {**f, j - k: i + 1}
            and pc_next == "LVR"
            and unchanged(b, n, i, j, k))


def LVR():
    return (pc == "LVR"
            and j_next == j + 1
            and pc_next == "L3"
            and unchanged(b, n, f, i, k))


def Terminating():
    return pc == "Done" and unchanged(vars_)


def Next():
    return (L3() or L5() or L6() or L7() or L8() or L9() or L10() or L11() or L12() or L13() or L14()
            or LVR()
            or Terminating())


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(pc == "Done")


def TypeInvariant():
    return (b in Corpus
            and n == ZLen(b)
            and f in functions(range(0, 2 * n + 1), range(0, 2 * n + 1) | {nil})
            and i in range(0, 2 * n + 1) | {nil}
            and j in range(0, 2 * n + 1) | {1}
            and k in ZIndices(b) | {0})


def IsLeastMinimalRotation(s, r):
    rotation = Rotation(s, r)
    return all(preceq(rotation, other.seq) and implies(rotation == other.seq, r <= other.shift)
               for other in Rotations(s))


def Correctness():
    return implies(pc == "Done", IsLeastMinimalRotation(b, k))
