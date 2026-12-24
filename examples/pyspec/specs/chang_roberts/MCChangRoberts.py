"""The model of ChangRoberts.py, from tlaplus/Examples:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/chang_roberts/MCChangRoberts.tla
"""

from Naturals import *

N = Constant()

msgs = Variable()
pc = Variable()
initiator = Variable()
state = Variable()

assume(N in Nat)

Id = {i: i for i in range(1, N + 1)}

instance("ChangRoberts")
