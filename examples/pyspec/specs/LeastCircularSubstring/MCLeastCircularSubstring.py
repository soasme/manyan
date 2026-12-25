"""The strings to rotate, bounded, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LeastCircularSubstring/MCLeastCircularSubstring.tla
"""

from Naturals import *
from LeastCircularSubstring import *

CharSetSize = Constant()
MaxStringLength = Constant()
ZSeqNat = range(0, MaxStringLength + 1)
MCCharacterSet = range(0, CharSetSize)
