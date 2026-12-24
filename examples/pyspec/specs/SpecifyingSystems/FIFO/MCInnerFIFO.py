"""The FIFO's model: the queue is bounded.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/FIFO/MCInnerFIFO.tla
(MIT, see specs/LICENSE.md)."""

from InnerFIFOInstanced import *

qLen = Constant()


def qConstraint():
    return Len(q) <= qLen
