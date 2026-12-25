"""Termination detection with messages in flight, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd998/AsyncTerminationDetection.tla
"""

from Naturals import *

N = Constant()
assume(N in Nat.difference({0}))

Node = range(0, N - 1 + 1)

active = Variable()
pending = Variable()
terminationDetected = Variable()


def TypeOK():
    return (active in functions(Node, BOOLEAN)
            and pending in functions(Node, Nat)
            and terminationDetected in BOOLEAN)


def terminated():
    return all(not active[n] and pending[n] == 0 for n in Node)


def Init():
    return (active in functions(Node, BOOLEAN)
            and pending == {n: 0 for n in Node}
            and terminationDetected in {False, terminated()})


def Terminate(i):
    return (active[i]
            and active_next == {**active, i: False}
            and pending_next == pending
            and terminationDetected_next in {terminationDetected, prime(terminated())})


def SendMsg(i, j):
    return active[i] and pending_next == {**pending, j: prior + 1} and unchanged(active, terminationDetected)


def RcvMsg(i):
    return (pending[i] > 0
            and active_next == {**active, i: True}
            and pending_next == {**pending, i: prior - 1}
            and unchanged(terminationDetected))


def DetectTermination():
    return terminated() and terminationDetected_next == True and unchanged(active, pending)


def Next():
    return (any(RcvMsg(i) or Terminate(i) for i in Node)
            or any(SendMsg(i, j) for i in Node for j in Node)
            or DetectTermination())


vars_ = (active, pending, terminationDetected)


def Fair():
    return WF(vars_, DetectTermination())


def Spec():
    return Init() and always(step(Next(), vars_)) and Fair()


def NextOrUnchanged():
    return Next() or unchanged(vars_)


def StateConstraint():
    return all(pending[n] <= 3 for n in Node)


def Safe():
    return implies(terminationDetected, terminated())


def Quiescence():
    return always(implies(terminated(), always(terminated())))


def Live():
    return leads_to(terminated(), terminationDetected)


def IndInv():
    return TypeOK() and Safe()


def StableActionInvariant():
    return implies(terminated(), prime(terminated()))
