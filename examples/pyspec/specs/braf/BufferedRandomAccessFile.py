"""A random access file behind a buffer, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/braf/BufferedRandomAccessFile.tla
"""

from Naturals import *
from Sequences import *
from TLC import *
from Common import *

BuffSz = Constant()
assume(BuffSz in Nat.difference({0}))

dirty = Variable()
length = Variable()
curr = Variable()
lo = Variable()
buff = Variable()
diskPos = Variable()
file_content = Variable()
file_pointer = Variable()
vars_ = (dirty, length, curr, lo, buff, diskPos, file_content, file_pointer)


def TypeOK():
    return (dirty in BOOLEAN
            and length in Offset
            and curr in Offset
            and lo in Offset
            and buff in Array(SymbolOrArbitrary, BuffSz)
            and diskPos in Offset
            and file_content in ArrayOfAnyLength(SymbolOrArbitrary)
            and ArrayLen(file_content) <= MaxOffset
            and file_pointer in Offset)


RelevantBufferContent = ArraySlice(buff, 0, Min(BuffSz, length - lo))
LogicalFileContent = (WriteToFile(file_content, lo, RelevantBufferContent)
                      if ArrayLen(RelevantBufferContent) > 0 else
                      file_content)


def DiskF(i):
    return ArrayGet(file_content, i) if i >= 0 and i < ArrayLen(file_content) else ArbitrarySymbol


BufferedIndexes = range(lo, Min(lo + BuffSz, length) - 1 + 1)


def Inv1():
    return length == ArrayLen(LogicalFileContent) and diskPos == file_pointer


def Inv2():
    return lo <= curr and curr < lo + BuffSz


def Inv3():
    return all(ArrayGet(LogicalFileContent, i) == ArrayGet(buff, i - lo) for i in BufferedIndexes)


def Inv4():
    return all(implies(i not in BufferedIndexes, ArrayGet(LogicalFileContent, i) == DiskF(i))
               for i in range(0, length - 1 + 1))


def Inv5():
    return implies(any(DiskF(i) != ArrayGet(buff, i - lo) for i in BufferedIndexes), dirty)


def Init():
    return (dirty == False
            and length == 0
            and curr == 0
            and lo == 0
            and buff in Array({ArbitrarySymbol}, BuffSz)
            and diskPos == 0
            and file_pointer == 0
            and file_content == EmptyArray)


def Flush(len_, diskPosA):
    return (file_content_next == WriteToFile(file_content, diskPosA, ArraySlice(buff, 0, len_))
            and file_pointer_next == diskPosA + len_
            and diskPos_next == lo + len_)


def FlushBuffer():
    len_ = Min(length - lo, BuffSz)
    return (dirty
            and (Flush(len_, lo) if len_ > 0 else unchanged(diskPos, file_pointer, file_content))
            and dirty_next == False
            and unchanged(length, curr, lo, buff))


def Loaded(fileOffset):
    return ArrayGet(file_content, fileOffset) if fileOffset < ArrayLen(file_content) else ArbitrarySymbol


def FillBuffer():
    diskPosA = lo_next
    return (buff_next == MkArray(BuffSz, {i: Loaded(diskPosA + i) for i in range(0, BuffSz + 1)})
            and file_pointer_next == Min(diskPosA + BuffSz, ArrayLen(file_content))
            and diskPos_next == Min(diskPosA + BuffSz, ArrayLen(file_content)))


def Seek(pos):
    return (curr_next == pos
            and (not dirty and lo_next == (pos // BuffSz) * BuffSz and FillBuffer()
                 if pos < lo or pos >= lo + BuffSz else
                 unchanged(lo, diskPos, file_pointer, buff))
            and unchanged(dirty, length, file_content))


def SetLength(newLength):
    return (file_content_next == TruncateOrExtendFile(file_content, newLength)
            and (file_pointer_next == newLength
                 if ArrayLen(file_content) > newLength and file_pointer > newLength else
                 file_pointer_next in Offset)
            and length_next == newLength
            and diskPos_next == file_pointer_next
            and (curr_next == newLength if curr > newLength else unchanged(curr))
            and buff_next == MkArray(BuffSz, {i: ArrayGet(buff, i) if lo + i < newLength else ArbitrarySymbol
                                              for i in range(0, BuffSz - 1 + 1)})
            and unchanged(dirty, lo))


def Read1(byte):
    return (Inv2()
            and curr < length
            and byte == ArrayGet(buff, curr - lo)
            and curr_next == curr + 1
            and unchanged(lo, diskPos, buff, file_pointer, dirty, file_content, length))


def Write1(byte):
    return (curr + 1 <= MaxOffset
            and Inv2()
            and buff_next == ArraySet(buff, curr - lo, byte)
            and curr_next == curr + 1
            and dirty_next == True
            and length_next == Max(length, curr_next)
            and unchanged(lo, diskPos, file_pointer, file_content))


def Read(data):
    numReadableWithoutSeeking = Min(lo + BuffSz, length) - curr
    numToRead = Min(ArrayLen(data), numReadableWithoutSeeking)
    buffOff = curr - lo
    return (Inv2()
            and numReadableWithoutSeeking >= 0
            and data == ArraySlice(buff, buffOff, buffOff + numToRead)
            and curr_next == curr + numToRead
            and unchanged(buff, dirty, diskPos, file_content, file_pointer, length, lo))


def WriteAtMost(data):
    numWriteableWithoutSeeking = Min(ArrayLen(data), lo + BuffSz - curr)
    buffOff = curr - lo
    return (Inv2()
            and curr + numWriteableWithoutSeeking <= MaxOffset
            and buff_next == ArrayConcat(ArrayConcat(ArraySlice(buff, 0, buffOff),
                                                     ArraySlice(data, 0, numWriteableWithoutSeeking)),
                                         ArraySlice(buff, buffOff + numWriteableWithoutSeeking, ArrayLen(buff)))
            and dirty_next == True
            and curr_next == curr + numWriteableWithoutSeeking
            and length_next == Max(length, curr_next)
            and unchanged(lo, diskPos, file_content, file_pointer))


def Next():
    return (FlushBuffer()
            or any(Seek(offset) or SetLength(offset) for offset in Offset)
            or any(Read1(symbol) or Write1(symbol) for symbol in SymbolOrArbitrary)
            or any(any(WriteAtMost(data) or Read(data) for data in Array(SymbolOrArbitrary, len_))
                   for len_ in range(1, MaxOffset + 1)))


def Spec():
    return Init() and always(step(Next(), vars_))


RAF = instance("RandomAccessFile", file_content=LogicalFileContent, file_pointer=curr)


def Safety():
    return RAF.Spec()


def FlushBufferCorrect():
    return always(step(implies(FlushBuffer(), unchanged(RAF.vars_)), vars_))


def SeekCorrect():
    return always(step(all(implies(Seek(offset), RAF.Seek(offset)) for offset in Offset), vars_))


def SetLengthCorrect():
    return always(step(all(implies(SetLength(offset), RAF.SetLength(offset)) for offset in Offset), vars_))


def SeekEstablishesInv2():
    return always(step(all(implies(Seek(offset), prime(Inv2())) for offset in Offset), vars_))


def Write1Correct():
    return always(step(all(implies(Write1(symbol), RAF.Write(SeqToArray((symbol,))))
                           for symbol in SymbolOrArbitrary), vars_))


def Read1Correct():
    return always(step(all(implies(Read1(symbol), RAF.Read(SeqToArray((symbol,))))
                           for symbol in SymbolOrArbitrary), vars_))


def WriteAtMostCorrect():
    return always(step(all(all(implies(WriteAtMost(data),
                                       any(RAF.Write(ArraySlice(data, 0, written))
                                           for written in range(1, len_ + 1)))
                               for data in Array(SymbolOrArbitrary, len_))
                           for len_ in range(1, MaxOffset + 1)), vars_))


def ReadCorrect():
    return always(step(all(all(implies(Read(data), RAF.Read(data)) for data in Array(SymbolOrArbitrary, len_))
                           for len_ in range(1, MaxOffset + 1)), vars_))


def FlushBufferPossibleWhenDirty():
    return implies(dirty, enabled(FlushBuffer()))


def FlushBufferMakesProgress():
    return always(step(implies(FlushBuffer(), not dirty_next), vars_))


def SeekCurrPossibleWhenNotDirty():
    return implies(not dirty, enabled(Seek(curr)))


def SeekCurrRestoresInv2():
    return always(step(implies(Seek(curr), prime(Inv2())), vars_))


def Inv2CanAlwaysBeRestored():
    return (always(FlushBufferPossibleWhenDirty())
            and FlushBufferMakesProgress()
            and always(SeekCurrPossibleWhenNotDirty())
            and SeekCurrRestoresInv2())


def Symmetry():
    return Permutations(Symbols)


def Alias():
    return {"BuffSz": BuffSz,
            "MaxOffset": MaxOffset,
            "dirty": dirty,
            "length": length,
            "curr": curr,
            "lo": lo,
            "buff": buff,
            "diskPos": diskPos,
            "file_content": file_content,
            "file_pointer": file_pointer,
            "abstract_contents": LogicalFileContent}
