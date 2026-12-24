"""DieHarder's model: a 3 gallon and a 5 gallon jug.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DieHard/MCDieHarder.tla
(MIT, see specs/LICENSE.md)."""

from DieHarder import *

MCJug = {"j1", "j2"}
MCCapacity = {j: case((j == "j1", 3), (j == "j2", 5)) for j in MCJug}
