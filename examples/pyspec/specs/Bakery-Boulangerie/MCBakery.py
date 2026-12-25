"""The bakery with bounded tickets, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Bakery-Boulangerie/MCBakery.tla
"""

from Bakery import *

MaxNat = Constant()
assume(MaxNat in Nat)
NatOverride = range(0, MaxNat + 1)
