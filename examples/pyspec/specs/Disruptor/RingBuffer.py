"""A ring buffer whose slots record who is reading and writing them, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Disruptor/RingBuffer.tla
"""

from Naturals import *
from FiniteSets import *

Size = Constant()  # the number of slots
Readers = Constant()
Writers = Constant()
Values = Constant()
NULL = Constant()
assume(Size in Nat.difference({0}))
assume(Writers != set())
assume(Readers != set())
assume(NULL not in Values)

ringbuffer = Variable()

LastIndex = Size - 1


def NoDataRaces():
    return all((ringbuffer.readers[i] == set() or ringbuffer.writers[i] == set())
               and Cardinality(ringbuffer.writers[i]) <= 1
               for i in range(0, LastIndex + 1))


def Init():
    return ringbuffer == {
        "slots": {i: NULL for i in range(0, LastIndex + 1)},
        "readers": {i: set() for i in range(0, LastIndex + 1)},
        "writers": {i: set() for i in range(0, LastIndex + 1)},
    }


def IndexOf(sequence):
    return sequence % Size


def Write(index, writer, value):
    return ringbuffer_next == {**ringbuffer,
                               "writers": {**prior, index: prior | {writer}},
                               "slots": {**prior, index: value}}


def EndWrite(index, writer):
    return ringbuffer_next == {**ringbuffer, "writers": {**prior, index: prior.difference({writer})}}


def BeginRead(index, reader):
    return ringbuffer_next == {**ringbuffer, "readers": {**prior, index: prior | {reader}}}


def Read(index):
    return ringbuffer.slots[index]


def EndRead(index, reader):
    return ringbuffer_next == {**ringbuffer, "readers": {**prior, index: prior.difference({reader})}}


def TypeOk():
    return ringbuffer in records(
        slots=union({functions(range(0, LastIndex + 1), Values | {NULL})}),
        readers=union({functions(range(0, LastIndex + 1), subsets(Readers))}),
        writers=union({functions(range(0, LastIndex + 1), subsets(Writers))}))
