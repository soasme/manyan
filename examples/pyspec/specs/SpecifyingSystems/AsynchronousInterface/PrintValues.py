"""Values TLC prints while it checks an assumption, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/AsynchronousInterface/PrintValues.tla
"""

from Naturals import *
from TLC import *


def PrintVal(id_, exp):
    return Print((id_, exp), True)


assume(PrintVal("Three more cats: ", {"cat": 1, "dog": "d"}.cat + 3)
       and PrintVal("Here's a record: ",
                    {**{"game": "baseball", "player": "Marris", "homers": 61},
                     "player": "McGuire",
                     "homers": prior + 9}))
