"""x + x is even, checked up to a bound, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/sums_even/MC_sums_even.tla
"""

from specs.sums_even.sums_even import *

MaxNat = Constant()
assume(MaxNat in Nat)
NatOverride = range(0, MaxNat + 1)
assume(T1())
