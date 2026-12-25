"""The model of the linearizable memory, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/CachingMemory/MCInternalMemory.tla
"""

from InternalMemory import *


def MCSend(p, d, oldMemInt, newMemInt):
    return newMemInt == (p, d)


def MCReply(p, d, oldMemInt, newMemInt):
    return newMemInt == (p, d)


MCInitMemInt = {(choose(p for p in Proc), NoVal)}
