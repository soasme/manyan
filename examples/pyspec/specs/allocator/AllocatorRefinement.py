"""The scheduling allocator implements the simple one, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/allocator/AllocatorRefinement.tla
"""

from SchedulingAllocator import *

Simple = instance("SimpleAllocator")


def SimpleAllocator():
    return Simple.SimpleAllocator()
