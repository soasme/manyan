"""A Disruptor with one producer and many consumers, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Disruptor/Disruptor_SPMC.tla
"""

from Integers import *
from FiniteSets import *
from Sequences import *

Writers = Constant()
Readers = Constant()
Size = Constant()
NULL = Constant()

assume(IsFiniteSet(Writers) and Cardinality(Writers) == 1)
assume(Readers != set())
assume(Size in Nat.difference({0}))
assume(Writers & Readers == set())

ringbuffer = Variable()
published = Variable()  # the producer's write cursor
read = Variable()  # the consumers' read cursors
pc = Variable()
consumed = Variable()  # what each reader has read, a history variable

vars_ = (ringbuffer, published, read, consumed, pc)

Access = "Access"
Advance = "Advance"


def Transition(t, from_, to):
    return pc[t] == from_ and pc_next == {**pc, t: to}


Buffer = instance("RingBuffer", Values=Int)


def Range(f):
    return {f[x] for x in domain(f)}


def MinReadSequence():
    return choose(m for m in Range(read) if all(m <= read[r] for r in Readers))


def BeginWrite(writer):
    next_ = published + 1
    index = Buffer.IndexOf(next_)
    min_read = MinReadSequence()
    return (min_read >= next_ - Size
            and Transition(writer, Advance, Access)
            and Buffer.Write(index, writer, next_)
            and unchanged(consumed, published, read))


def EndWrite(writer):
    next_ = published + 1
    index = Buffer.IndexOf(next_)
    return (Transition(writer, Access, Advance)
            and Buffer.EndWrite(index, writer)
            and published_next == next_
            and unchanged(consumed, read))


def BeginRead(reader):
    next_ = read[reader] + 1
    index = Buffer.IndexOf(next_)
    return (published >= next_
            and Transition(reader, Advance, Access)
            and Buffer.BeginRead(index, reader)
            and consumed_next == {**consumed, reader: Append(prior, Buffer.Read(index))}
            and unchanged(published, read))


def EndRead(reader):
    next_ = read[reader] + 1
    index = Buffer.IndexOf(next_)
    return (Transition(reader, Access, Advance)
            and Buffer.EndRead(index, reader)
            and read_next == {**read, reader: next_}
            and unchanged(consumed, published))


def Init():
    return (Buffer.Init()
            and published == -1
            and read == {r: -1 for r in Readers}
            and consumed == {r: () for r in Readers}
            and pc == {a: Advance for a in Writers | Readers})


def Next():
    return (any(BeginWrite(w) for w in Writers)
            or any(EndWrite(w) for w in Writers)
            or any(BeginRead(r) for r in Readers)
            or any(EndRead(r) for r in Readers))


def Fairness():
    return (all(WF(vars_, BeginRead(r)) for r in Readers)
            and all(WF(vars_, EndRead(r)) for r in Readers))


def Spec():
    return Init() and always(step(Next(), vars_)) and Fairness()


def NoDataRaces():
    return Buffer.NoDataRaces()


def TypeOk():
    return (Buffer.TypeOk()
            and published in Int
            and read in functions(Readers, Int)
            and consumed in functions(Readers, Seq(Nat))
            and pc in functions(Writers | Readers, {Access, Advance}))
