"""The nodes, and logs of a bounded length, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CheckpointCoordination/MCCheckpointCoordination.tla
"""

from CheckpointCoordination import *
from FiniteSets import *
from Naturals import *
from TLC import *

MaxLog = Constant()
MaxNat = Constant()
MCNat = range(0, MaxNat + 1)
MCLogIndex = range(1, MaxLog + 1)


def StateConstraint():
    return OpenIndices != set()


NodeSymmetry = Permutations(Node)
CC = instance("CheckpointCoordination")


def IncorrectlyOptimizedShouldReplaceLease(currentLease):
    return CC.ShouldReplaceLease(currentLease) or currentLease.node == Leader
