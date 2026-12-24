"""The model on five nodes, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/YoYo/MCYoYoPruning.tla
"""

from Integers import *

Nodes = range(1, 6)
Edges = {{1, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}}

active = Variable()
phase = Variable()
incoming = Variable()
outgoing = Variable()
mailbox = Variable()

instance("YoYoPruning")
