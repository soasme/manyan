"""The handshake around a value that no step changes, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TwoPhase/MCTwoPhase.tla
"""

def XInit(v):
    return v == 0


def XAct(i, xInit, xNext):
    return xNext == xInit


p = Variable()
c = Variable()
x = Variable()

instance("TwoPhase")
