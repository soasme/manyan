"""The majority vote over sequences of at most `bound` of three values.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Majority/MCMajority.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *

A = Constant()
B = Constant()
C = Constant()
bound = Constant()

assume(bound in Nat)

Value = {A, B, C}


def BoundedSeq(S):
    return union({functions(range(1, n + 1), S) for n in range(0, bound + 1)})


seq = Variable()
i = Variable()
cand = Variable()
cnt = Variable()

instance("Majority")
