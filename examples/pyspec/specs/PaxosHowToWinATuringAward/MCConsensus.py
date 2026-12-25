"""The Toolbox's model of consensus, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/PaxosHowToWinATuringAward/MCConsensus.tla
"""

from Consensus import *

a = Constant()
b = Constant()
c = Constant()

const_156017750645611000 = {a, b, c}
