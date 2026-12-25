"""The model of Disruptor_MPMC.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Disruptor/MCDisruptor_MPMC.tla
"""

from Disruptor_MPMC import *

MaxPublished = Constant()  # bounds the model
assume(MaxPublished in Nat.difference({0}))


def StateConstraint():
    return next_sequence <= MaxPublished


def Liveliness():
    return all(eventually(always(implies(i in range(0, AvailablePublishedSequence() + 1),
                                         Len(consumed[r]) >= i + 1 and consumed[r][i + 1] == i)))
               for r in Readers for i in range(0, MaxPublished))
