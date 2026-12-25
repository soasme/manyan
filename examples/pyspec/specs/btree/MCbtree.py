"""The model of btree.py, with keys and nodes bounded, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/btree/MCbtree.tla
"""

from btree import *

MaxKey = Constant()
MaxNode = Constant()
assume(MaxKey in Nat.difference({0}))
assume(MaxNode in Nat)

MCKeys = range(1, MaxKey + 1)
MCNodes = range(1, MaxNode + 1)


def FreeNodesRemain():
    return any(IsFree(n) for n in Nodes)
