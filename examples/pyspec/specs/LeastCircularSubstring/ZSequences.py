"""Sequences indexed from zero, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LeastCircularSubstring/ZSequences.tla
"""

from FiniteSets import *
from Naturals import *
from Sequences import *

EmptyZSeq = ()


def ZIndices(s):
    return set() if s == EmptyZSeq else domain(s)


def ZSeqOfLength(S, n):
    return {EmptyZSeq} if n == 0 else functions(range(0, n), S)


def ZSeq(S):
    return union({ZSeqOfLength(S, n) for n in Nat})


def ZLen(s):
    return 0 if s == EmptyZSeq else Cardinality(domain(s))


def ZSeqFromSeq(seq):
    return EmptyZSeq if seq == () else {i: seq[i + 1] for i in range(0, Len(seq))}


def SeqFromZSeq(zseq):
    return () if zseq == EmptyZSeq else {i: zseq[i - 1] for i in range(1, ZLen(zseq) + 1)}


def preceq(a, b):
    s1len = ZLen(a)
    s2len = ZLen(b)

    def IsLexLeq(s1, s2, i):
        return case((i == s1len or i == s2len, s1len <= s2len),
                    (s1[i] < s2[i], True),
                    (s1[i] > s2[i], False),
                    other=IsLexLeq(s1, s2, i + 1))

    return IsLexLeq(a, b, 0)


def Rotation(s, r):
    return EmptyZSeq if s == EmptyZSeq else {i: s[(i + r) % ZLen(s)] for i in ZIndices(s)}


def Rotations(s):
    return set() if s == EmptyZSeq else {{"shift": r, "seq": Rotation(s, r)} for r in ZIndices(s)}
