"""Detecting termination, as one step that sees every node.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd840/SyncTerminationDetection.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

N = Constant()

assume(N in Nat.difference({0}))

Node = range(0, N)
active = Variable()
terminationDetected = Variable()


def TypeOK():
    return active in functions(Node, BOOLEAN) and terminationDetected in BOOLEAN


def terminated():
    return all(not active[n] for n in Node)


def Init():
    return active in functions(Node, BOOLEAN) and terminationDetected in {False, terminated()}


def Terminate(i):
    return (active[i] and active_next == {**active, i: False}
            and terminationDetected_next in {terminationDetected, prime(terminated())})


def Wakeup(i, j):
    return active[i] and active_next == {**active, j: True} and unchanged(terminationDetected)


def DetectTermination():
    return terminated() and terminationDetected_next == True and unchanged(active)


def Next():
    return (any(Terminate(i) for i in Node)
            or any(Wakeup(i, j) for i in Node for j in Node)
            or DetectTermination())


vars = (active, terminationDetected)
Fair = WF(vars, DetectTermination())


def Spec():
    return Init() and always(step(Next(), vars)) and Fair


def TDCorrect():
    return implies(terminationDetected, terminated())


def Quiescence():
    return always(implies(terminated(), always(terminated())))


def Liveness():
    return leads_to(terminated(), terminationDetected)
