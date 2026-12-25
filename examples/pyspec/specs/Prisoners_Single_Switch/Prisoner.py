"""The puzzle of the prisoners and one light switch, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Prisoners_Single_Switch/Prisoner.tla
"""

from FiniteSets import *
from Naturals import *

Prisoner = Constant()
Light_Unknown = Constant()
assume(Light_Unknown in BOOLEAN)

count = Variable()
announced = Variable()
signalled = Variable()
light = Variable()
has_visited = Variable()
vars_ = (count, announced, signalled, light, has_visited)

SignalLimit = 2 if Light_Unknown else 1

VictoryThreshold = Cardinality(Prisoner) * 2 - 1 if Light_Unknown else Cardinality(Prisoner)

DesignatedCounter = choose(p for p in Prisoner if True)

NormalPrisoner = Prisoner.difference({DesignatedCounter})


def Init():
    return (count == 1
            and announced == False
            and signalled == {p: 0 for p in NormalPrisoner}
            and ((Light_Unknown and light in {"off", "on"}) or (not Light_Unknown and light == "off"))
            and has_visited == set())


def CounterAction(p):
    return (p == DesignatedCounter
            and ((light_next == "off" and count_next == count + 1) if light == "on" else unchanged(light, count))
            and announced_next == (count_next >= VictoryThreshold)
            and unchanged(signalled))


def StandardAction(p):
    return (p in NormalPrisoner
            and ((light_next == "on" and signalled_next == {**signalled, p: prior + 1})
                 if light == "off" and signalled[p] < SignalLimit else
                 unchanged(light, signalled))
            and unchanged(count, announced))


def WardenAction(p):
    return (CounterAction(p) or StandardAction(p)) and has_visited_next == has_visited | {p}


def Next():
    return any(WardenAction(p) for p in Prisoner)


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, WardenAction(p)) for p in Prisoner)


def Terminating():
    return eventually(announced)


def TypeOK():
    return (count in range(1, VictoryThreshold + 1 + 1)
            and announced in BOOLEAN
            and signalled in functions(NormalPrisoner, range(0, 3))
            and light in {"off", "on"}
            and has_visited.issubset(Prisoner))


def VictoryOK():
    return implies(announced, has_visited == Prisoner)
