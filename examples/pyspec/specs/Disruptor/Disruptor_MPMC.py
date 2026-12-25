"""A Disruptor with many producers and many consumers, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Disruptor/Disruptor_MPMC.tla
"""

from Integers import *
from FiniteSets import *
from Sequences import *

Writers = Constant()
Readers = Constant()
Size = Constant()
NULL = Constant()

assume(Writers != set())
assume(Readers != set())
assume(Size in Nat.difference({0}))
assume(Writers & Readers == set())

ringbuffer = Variable()
next_sequence = Variable()  # shared counter for claiming a sequence
claimed_sequence = Variable()  # the sequence each writer claimed
published = Variable()  # whether each slot is published
read = Variable()
pc = Variable()
consumed = Variable()

vars_ = (ringbuffer, next_sequence, claimed_sequence, published, read, consumed, pc)

Access = "Access"
Advance = "Advance"


def Transition(t, from_, to):
    return pc[t] == from_ and pc_next == {**pc, t: to}


Buffer = instance("RingBuffer", Values=Int)


def Range(f):
    return {f[x] for x in domain(f)}


def MinReadSequence():
    return choose(m for m in Range(read) if all(m <= read[r] for r in Readers))


def Xor(A, B):
    return A == (not B)


def MinClaimedSequence():
    return choose(m for m in Range(claimed_sequence) if all(m <= claimed_sequence[w] for w in Writers))


# A slot is published when its flag says the parity of the round.
def IsPublished(sequence):
    index = Buffer.IndexOf(sequence)
    round_ = sequence // Size
    is_even = round_ % 2 == 0
    return published[index] == is_even


def Publish(sequence):
    index = Buffer.IndexOf(sequence)
    return published_next == {**published, index: Xor(True, prior)}


def AvailablePublishedSequence():
    guaranteed_published = MinClaimedSequence() - 1
    candidate_sequences = {guaranteed_published} | Range(claimed_sequence)
    return choose(m for m in candidate_sequences
                  if implies(IsPublished(m),
                             not any(claimed_sequence[w] == m + 1 and IsPublished(claimed_sequence[w])
                                     for w in Writers)))


def BeginWrite(writer):
    seq = next_sequence
    index = Buffer.IndexOf(seq)
    min_read = MinReadSequence()
    return (min_read >= seq - Size
            and claimed_sequence_next == {**claimed_sequence, writer: seq}
            and next_sequence_next == seq + 1
            and Transition(writer, Advance, Access)
            and Buffer.Write(index, writer, seq)
            and unchanged(consumed, published, read))


def EndWrite(writer):
    seq = claimed_sequence[writer]
    index = Buffer.IndexOf(seq)
    return (Transition(writer, Access, Advance)
            and Buffer.EndWrite(index, writer)
            and Publish(seq)
            and unchanged(claimed_sequence, next_sequence, consumed, read))


def BeginRead(reader):
    next_ = read[reader] + 1
    index = Buffer.IndexOf(next_)
    return (IsPublished(next_)
            and Transition(reader, Advance, Access)
            and Buffer.BeginRead(index, reader)
            and consumed_next == {**consumed, reader: Append(prior, Buffer.Read(index))}
            and unchanged(claimed_sequence, next_sequence, published, read))


def EndRead(reader):
    next_ = read[reader] + 1
    index = Buffer.IndexOf(next_)
    return (Transition(reader, Access, Advance)
            and Buffer.EndRead(index, reader)
            and read_next == {**read, reader: next_}
            and unchanged(claimed_sequence, next_sequence, consumed, published))


def Init():
    return (Buffer.Init()
            and next_sequence == 0
            and claimed_sequence == {w: -1 for w in Writers}
            and published == {i: False for i in range(0, Buffer.LastIndex + 1)}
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
            and next_sequence in Nat
            and claimed_sequence in functions(Writers, Int)
            and published in functions(range(0, Buffer.LastIndex + 1), {True, False})
            and read in functions(Readers, Int)
            and consumed in functions(Readers, Seq(Nat))
            and pc in functions(Writers | Readers, {Access, Advance}))
