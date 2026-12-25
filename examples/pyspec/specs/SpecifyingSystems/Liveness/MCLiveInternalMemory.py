"""The model of the memory with fairness, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/Liveness/MCLiveInternalMemory.tla
"""

from LiveInternalMemory import *


def MCSend(p, d, oldMemInt, newMemInt):
    return newMemInt == (p, d)


def MCReply(p, d, oldMemInt, newMemInt):
    return newMemInt == (p, d)


MCInitMemInt = {(choose(p for p in Proc), NoVal)}
