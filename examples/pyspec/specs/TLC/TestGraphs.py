"""The model checker, run on one of the graphs, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TLC/TestGraphs.tla
"""

from StateGraphs import *

null = Constant()

S = Variable()
C = Variable()
state = Variable()
successors = Variable()
i = Variable()
counterexample = Variable()
T = Variable()
L = Variable()
pc = Variable()

# TLA+ reads the K environment variable of IOUtils, 1 unless it is set
Workers = 1

instance("TLCMC", StateGraph=TestCase.g, ViolationStates=TestCase.v, K=Workers,
         Constraint=lambda s, l: True, Counterexamples=TestCase.cx)
