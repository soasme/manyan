"""The model of FindHighest.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LearnProofs/MCFindHighest.tla
"""

from FindHighest import *

MaxLength = Constant()
MaxNat = Constant()
assume(MaxLength in Nat)
assume(MaxNat in Nat)


def MCConstraint():
    return Len(f) <= MaxLength


MCNat = range(0, MaxNat + 1)


def MCSeq(S):
    return union({functions(range(1, n + 1), S) for n in Nat})
