"""The puzzle's toolbox model 1, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CarTalkPuzzle/CarTalkPuzzle.toolbox/Model_1/MC.tla
"""

from specs.CarTalkPuzzle.CarTalkPuzzle import *
from TLC import *

const_131986752160123000 = 40
const_131986752161624000 = 4

assume(PrintT(("$!@$!@$!@$!@$!", (3 ** 5 - 1, 40 + 3 ** 4))))
