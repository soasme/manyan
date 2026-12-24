"""Dijkstra's termination detection in a ring, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd840/EWD840.tla
"""

from Naturals import *

N = Constant()
assume(N in Nat.difference({0}))

active = Variable()
color = Variable()
tpos = Variable()
tcolor = Variable()

Node = range(0, N - 1 + 1)
Color = {"white", "black"}


def TypeOK():
    return (active in functions(Node, BOOLEAN)
            and color in functions(Node, Color)
            and tpos in Node
            and tcolor in Color)


def Init():
    return (active in functions(Node, BOOLEAN)
            and color in functions(Node, Color)
            and tpos in Node
            and tcolor == "black")


def InitiateProbe():
    return (tpos == 0
            and (tcolor == "black" or color[0] == "black")
            and tpos_next == N - 1
            and tcolor_next == "white"
            and active_next == active
            and color_next == {**color, 0: "white"})


def PassToken(i):
    return (tpos == i
            and (not active[i] or color[i] == "black" or tcolor == "black")
            and tpos_next == i - 1
            and tcolor_next == ("black" if color[i] == "black" else tcolor)
            and active_next == active
            and color_next == {**color, i: "white"})


def System():
    return InitiateProbe() or any(PassToken(i) for i in Node.difference({0}))


def SendMsg(i):
    return (active[i]
            and any(active_next == {**active, j: True}
                    and color_next == {**color, i: "black" if j > i else prior}
                    for j in Node.difference({i}))
            and unchanged(tpos, tcolor))


def Deactivate(i):
    return active[i] and active_next == {**active, i: False} and unchanged(color, tpos, tcolor)


def Environment():
    return any(SendMsg(i) or Deactivate(i) for i in Node)


def Next():
    return System() or Environment()


vars_ = (active, color, tpos, tcolor)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, System())


def TokenAlwaysBlack():
    return tcolor == "black"


def NeverChangeColor():
    return always(step(unchanged(color), vars_))


def terminated():
    return all(not active[i] for i in Node)


def terminationDetected():
    return tpos == 0 and tcolor == "white" and color[0] == "white" and not active[0]


def TerminationDetection():
    return implies(terminationDetected(), terminated())


def Liveness():
    return leads_to(terminated(), terminationDetected())


def FalseLiveness():
    return leads_to(all(always(eventually(not active[i])) for i in Node), terminationDetected())


def SpecWFNext():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def AllNodesTerminateIfNoMessages():
    return implies(eventually(always(step(all(not SendMsg(i) for i in Node), vars_))),
                   eventually(all(not active[i] for i in Node)))


def Inv():
    return (all(implies(tpos < i, not active[i]) for i in Node)
            or any(color[j] == "black" for j in range(0, tpos + 1))
            or tcolor == "black")


def CheckInductiveSpec():
    return TypeOK() and Inv() and always(step(Next(), vars_))


TD = instance("SyncTerminationDetection")


def TDSpec():
    return TD.Spec()
