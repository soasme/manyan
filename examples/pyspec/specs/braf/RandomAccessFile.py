"""A random access file, as a user sees it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/braf/RandomAccessFile.tla
"""

from Naturals import *
from Sequences import *
from Common import *

file_content = Variable()
file_pointer = Variable()
vars_ = (file_content, file_pointer)


def TypeOK():
    return (file_content in ArrayOfAnyLength(SymbolOrArbitrary)
            and ArrayLen(file_content) <= MaxOffset
            and file_pointer in Offset)


def Init():
    return file_content == EmptyArray and file_pointer == 0


def Seek(new_offset):
    return new_offset in Offset and file_pointer_next == new_offset and unchanged(file_content)


def SetLength(new_length):
    return (file_content_next == TruncateOrExtendFile(file_content, new_length)
            and (file_pointer_next == new_length
                 if ArrayLen(file_content) > new_length and file_pointer > new_length else
                 file_pointer_next in Offset))


def Read(output):
    return (output == ArraySlice(file_content, file_pointer,
                                 Min(file_pointer + ArrayLen(output), ArrayLen(file_content)))
            and file_pointer_next == file_pointer + ArrayLen(output)
            and unchanged(file_content))


def Write(data):
    return (file_pointer + ArrayLen(data) <= MaxOffset
            and file_content_next == WriteToFile(file_content, file_pointer, data)
            and file_pointer_next == file_pointer + ArrayLen(data))


def Next():
    return (any(Seek(offset) or SetLength(offset) for offset in Offset)
            or any(any(Write(data) or Read(data) for data in Array(SymbolOrArbitrary, len_))
                   for len_ in range(1, MaxOffset + 1)))


def Spec():
    return Init() and always(step(Next(), vars_))
