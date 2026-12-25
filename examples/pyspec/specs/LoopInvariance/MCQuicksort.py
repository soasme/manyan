"""The model of Quicksort, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LoopInvariance/MCQuicksort.tla
"""

from Quicksort import *

MaxSeqLen = Constant()
assume(MaxSeqLen in Nat)


def LimitedSeq(S):
    return union({functions(range(1, n + 1), S) for n in range(1, MaxSeqLen + 1)})
