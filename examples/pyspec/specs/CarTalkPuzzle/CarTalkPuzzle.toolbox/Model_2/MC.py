"""The puzzle's toolbox model 2, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CarTalkPuzzle/CarTalkPuzzle.toolbox/Model_2/MC.tla
"""

from specs.CarTalkPuzzle.CarTalkPuzzle import *
from TLC import *

assume(PrintT(("$!@$!@$!@$!@$!", AllSolutions)))
