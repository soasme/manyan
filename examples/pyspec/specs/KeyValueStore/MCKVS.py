"""The model of the key-value store, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/KeyValueStore/MCKVS.tla
"""

from KeyValueStore import *
from TLC import Permutations


def TxIdSymmetric():
    return Permutations(TxId)
