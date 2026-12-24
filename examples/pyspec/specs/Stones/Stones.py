"""The fewest stones that weigh every weight, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Stones/Stones.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *
from TLC import *

W = Constant()
N = Constant()
assume(W in Nat and N in range(1, W + 1))


def SeqSum(s):
    return 0 if Len(s) == 0 else Head(s) + SeqSum(Tail(s))


def Partitions(seq, wt):
    r = N - Len(seq)
    max_ = wt if Len(seq) == 0 else Head(seq)
    S = {x for x in range(1, max_ + 1) if r - 1 <= wt - x and wt <= x * r}
    return {seq} if Len(seq) == N else union({Partitions(concat((x,), seq), wt - x) for x in S})


def Weighs(seq, wt):
    return any(SeqSum({i: coef[i] * seq[i] for i in range(1, N + 1)}) == wt
               for coef in functions(range(1, N + 1), range(-1, 2)))


assume(any(PrintT(p) if all(Weighs(p, wt) for wt in range(1, W + 1)) else False for p in Partitions((), W))
       or PrintT("No solution"))
