"""The jugs the two solvers get, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DieHard/MCDieHardest.tla
"""

from specs.DieHard.DieHardest import *

MCGoal = 4
MCCapacity1 = override(maps_to("j1", 5), maps_to("j2", 3))
MCCapacity2 = override(override(maps_to("j1", 5), maps_to("j2", 3)), maps_to("j3", 3))
MCCapacities = (MCCapacity1, MCCapacity2)
