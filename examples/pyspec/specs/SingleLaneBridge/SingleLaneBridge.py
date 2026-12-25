"""Cars crossing a bridge of one lane, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SingleLaneBridge/SingleLaneBridge.tla
"""

from Naturals import *
from FiniteSets import *
from Sequences import *

CarsRight = Constant()
CarsLeft = Constant()
Bridge = Constant()
Positions = Constant()

Location = Variable()
WaitingBeforeBridge = Variable()
vars_ = (Location, WaitingBeforeBridge)

StartPos = choose(min_ for min_ in Positions if all(min_ <= p for p in Positions))
EndPos = choose(max_ for max_ in Positions if all(max_ >= p for p in Positions))
StartBridge = choose(min_ for min_ in Bridge if all(min_ <= e for e in Bridge))
EndBridge = choose(max_ for max_ in Bridge if all(max_ >= e for e in Bridge))

assume(CarsRight & CarsLeft == set())
assume(Cardinality(CarsRight | CarsLeft) != 0)
assume(StartPos < StartBridge and EndPos > EndBridge and Cardinality(Bridge) < Cardinality(Positions))


def SeqFromSet(S):
    x = choose(x for x in S if True)
    return () if S == set() else concat((x,), SeqFromSet(S.difference({x})))


Cars = CarsRight | CarsLeft
CarsInBridge = {c for c in Cars if Location[c] in Bridge}
CarsBeforeBridge = ({car for car in CarsRight if EndPos - EndBridge == 1}
                    | {car for car in CarsLeft if StartBridge - StartPos == 1})


def RMove(pos):
    return pos - 1 if pos > StartPos else EndPos


def LMove(pos):
    return pos + 1 if pos < EndPos else StartPos


def NextLocation(car):
    return RMove(Location[car]) if car in CarsRight else LMove(Location[car])


def ChangeLocation(car):
    return ((WaitingBeforeBridge_next == Append(WaitingBeforeBridge, car)
             if car in CarsRight and NextLocation(car) == EndBridge + 1
             or car in CarsLeft and NextLocation(car) == StartBridge - 1
             else unchanged(WaitingBeforeBridge))
            and Location_next == {**Location, car: NextLocation(car)})


def HaveSameDirection(car):
    return (car in CarsRight and all(c in CarsRight for c in CarsInBridge)
            or car in CarsLeft and all(c in CarsLeft for c in CarsInBridge))


def MoveOutsideBridge(car):
    return NextLocation(car) not in Bridge and ChangeLocation(car)


def MoveInsideBridge(car):
    return (car in CarsInBridge
            and all(Location[c] != NextLocation(car) for c in Cars)
            and ChangeLocation(car))


def EnterBridge():
    return (CarsInBridge == set()
            and Len(WaitingBeforeBridge) != 0
            and Location_next == {**Location, Head(WaitingBeforeBridge): NextLocation(Head(WaitingBeforeBridge))}
            and WaitingBeforeBridge_next == Tail(WaitingBeforeBridge)
            or Len(WaitingBeforeBridge) != 0
            and Head(WaitingBeforeBridge) not in CarsInBridge
            and HaveSameDirection(Head(WaitingBeforeBridge))
            and all(Location[c] != NextLocation(Head(WaitingBeforeBridge)) for c in Cars)
            and Location_next == {**Location, Head(WaitingBeforeBridge): NextLocation(Head(WaitingBeforeBridge))}
            and WaitingBeforeBridge_next == Tail(WaitingBeforeBridge))


def Init():
    return (Location == {c: EndPos if c in CarsRight else StartPos for c in Cars}
            and WaitingBeforeBridge == SeqFromSet(CarsBeforeBridge))


def Next():
    return any(EnterBridge() or MoveOutsideBridge(car) or MoveInsideBridge(car) for car in Cars)


def Fairness():
    return (all(WF(vars_, MoveOutsideBridge(car)) for car in Cars)
            and all(WF(vars_, MoveInsideBridge(car)) for car in Cars)
            and all(WF(vars_, EnterBridge()) for car in Cars))


def Spec():
    return Init() and always(step(Next(), vars_)) and Fairness()


def Invariants():
    return (all(implies(Location[a] in Bridge and Location[a] == Location[b], a == b) for a in Cars for b in Cars)
            and Cardinality(CarsInBridge) < Cardinality(Bridge) + 1
            and all(not (Location[r] in Bridge and Location[l] in Bridge) for r, l in product(CarsRight, CarsLeft)))


def TypeOK():
    return Location in functions(Cars, Positions) and Len(WaitingBeforeBridge) <= Cardinality(Cars)


def CarsInBridgeExitBridge():
    return all(leads_to(Location[car] in Bridge, Location[car] not in Bridge) for car in Cars)


def CarsEnterBridge():
    return all(leads_to(Location[car] not in Bridge, Location[car] in Bridge) for car in Cars)
