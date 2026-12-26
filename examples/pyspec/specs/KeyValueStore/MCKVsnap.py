"""The model of the snapshot-isolation store, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/KeyValueStore/MCKVsnap.tla
"""

from KVsnap import *
from TLC import Permutations


def TxIdSymmetric():
    return Permutations(TxId)
