"""The toolbox model LSpec-model of Dijkstra's mutual exclusion, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dijkstra-mutex/DijkstraMutex.toolbox/LSpec-model/MC.tla
"""

from DijkstraMutex import *
from TLC import *

p1 = Constant()
p2 = Constant()
p3 = Constant()

const_1293897152927428000 = {p1, p2, p3}


def spec_1293897152943429000():
    return LSpec()


def inv_1293897152959430000():
    return MutualExclusion()


def prop_1293897152974431000():
    return DeadlockFreedom()
