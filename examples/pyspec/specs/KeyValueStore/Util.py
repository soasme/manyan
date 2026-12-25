"""The utilities of the key-value store's modules that its checks reach, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/KeyValueStore/Util.tla
"""

from Naturals import *
from Sequences import *


def Index(seq, e):
    return choose(i for i in range(1, len(seq) + 1) if seq[i] == e)


def SeqToSet(s):
    return {s[i] for i in domain(s)}


def ReduceSeq(op, seq, acc):
    """FoldFunction, from the left: its callers' results do not depend on the direction."""
    return acc if len(seq) == 0 else ReduceSeq(op, Tail(seq), op(Head(seq), acc))


def INTERSECTION(setOfSets):
    return {x for x in union(setOfSets) if all(x in s for s in setOfSets)}


def PermSeqs(S):
    return {()} if S == set() else union({{Append(sq, x) for sq in PermSeqs(S.difference({x}))} for x in S})
