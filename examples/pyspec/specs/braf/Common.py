"""Arrays and offsets of a random access file, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/braf/Common.tla
"""

from Naturals import *
from Sequences import *
from FiniteSets import *

Symbols = Constant()
ArbitrarySymbol = Constant()
MaxOffset = Constant()

assume(ArbitrarySymbol not in Symbols)
assume(IsFiniteSet(Symbols))
assume(Symbols != set())
assume(MaxOffset in Nat)

Offset = range(0, MaxOffset + 1)
SymbolOrArbitrary = Symbols | {ArbitrarySymbol}


def Min(a, b):
    return a if a <= b else b


def Max(a, b):
    return b if a <= b else a


def ArrayOfAnyLength(T):
    return records(elems=Seq(T))


def Array(T, len_):
    return records(elems=functions(range(1, len_ + 1), T))


def ConstArray(len_, x):
    return {"elems": {i: x for i in range(1, len_ + 1)}}


def MkArray(len_, f):
    return {"elems": {i: f[i - 1] for i in range(1, len_ + 1)}}


EmptyArray = {"elems": ()}


def ArrayLen(a):
    return Len(a.elems)


def ArrayToSeq(a):
    return a.elems


def SeqToArray(seq):
    return {"elems": seq}


def ArrayGet(a, i):
    return a.elems[i + 1]


def ArraySet(a, i, x):
    return {**a, "elems": {**prior, i + 1: x}}


def ArraySlice(a, startInclusive, endExclusive):
    return {"elems": SubSeq(a.elems, startInclusive + 1, endExclusive)}


def ArrayConcat(a1, a2):
    return {"elems": concat(a1.elems, a2.elems)}


def WriteToFile(file, offset, data_to_write):
    file_len = ArrayLen(file)
    data_len = ArrayLen(data_to_write)
    length = Max(file_len, offset + data_len)
    return MkArray(length, {i: case((i < offset, ArrayGet(file, i) if i < file_len else ArbitrarySymbol),
                                    (i >= offset and i < offset + data_len, ArrayGet(data_to_write, i - offset)),
                                    (i >= offset + data_len, ArrayGet(file, i)))
                            for i in range(0, length - 1 + 1)})


def TruncateOrExtendFile(file, new_length):
    return (ArrayConcat(file, ConstArray(new_length - ArrayLen(file), ArbitrarySymbol))
            if new_length > ArrayLen(file) else
            ArraySlice(file, 0, new_length))
