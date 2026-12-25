"""Elevators that serve the people who call them, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MultiCarElevator/Elevator.tla
"""

from Integers import *

Person = Constant()
Elevator = Constant()
FloorCount = Constant()

assume(FloorCount in Nat.difference({0}))

PersonState = Variable()
ActiveElevatorCalls = Variable()
ElevatorState = Variable()

Vars = (PersonState, ActiveElevatorCalls, ElevatorState)

Floor = range(1, FloorCount + 1)

Direction = {"Up", "Down"}

ElevatorCall = records(floor=Floor, direction=Direction)

ElevatorDirectionState = Direction | {"Stationary"}


def GetDistance(f1, f2):
    return f1 - f2 if f1 > f2 else f2 - f1


def GetDirection(current, destination):
    return "Up" if destination > current else "Down"


def CanServiceCall(e, c):
    eState = ElevatorState[e]
    return c.floor == eState.floor and c.direction == eState.direction


def PeopleWaiting(f, d):
    return {p for p in Person
            if PersonState[p].location == f
            and PersonState[p].waiting
            and GetDirection(PersonState[p].location, PersonState[p].destination) == d}


def TypeInvariant():
    return (PersonState in functions(Person, records(location=Floor | Elevator, destination=Floor, waiting=BOOLEAN))
            and ActiveElevatorCalls.issubset(ElevatorCall)
            and ElevatorState in functions(Elevator, records(floor=Floor, direction=ElevatorDirectionState,
                                                             doorsOpen=BOOLEAN, buttonsPressed=subsets(Floor))))


def SafetyInvariant():
    return (all(all(any(PersonState[p].location == e and PersonState[p].destination == f for p in Person)
                    for f in ElevatorState[e].buttonsPressed)
                for e in Elevator)
            and all(all(implies(PersonState[p].location == e
                                and ElevatorState[e].floor != PersonState[p].destination,
                                ElevatorState[e].direction
                                == GetDirection(ElevatorState[e].floor, PersonState[p].destination))
                        for e in Elevator)
                    for p in Person)
            and all(PeopleWaiting(c.floor, c.direction) != set() for c in ActiveElevatorCalls))


def TemporalInvariant():
    return (all(leads_to(c in ActiveElevatorCalls, any(CanServiceCall(e, c) for e in Elevator))
                for c in ElevatorCall)
            and all(leads_to(PersonState[p].waiting, PersonState[p].location == PersonState[p].destination)
                    for p in Person))


def PickNewDestination(p):
    pState = PersonState[p]
    return (not pState.waiting
            and pState.location in Floor
            and any(f != pState.location
                    and PersonState_next == {**PersonState, p: {**prior, "destination": f}}
                    for f in Floor)
            and unchanged(ActiveElevatorCalls, ElevatorState))


def CallElevator(p):
    pState = PersonState[p]
    call = {"floor": pState.location, "direction": GetDirection(pState.location, pState.destination)}
    return (not pState.waiting
            and pState.location != pState.destination
            and ActiveElevatorCalls_next == (
                ActiveElevatorCalls
                if any(CanServiceCall(e, call) and ElevatorState[e].doorsOpen for e in Elevator)
                else ActiveElevatorCalls | {call})
            and PersonState_next == {**PersonState, p: {**prior, "waiting": True}}
            and unchanged(ElevatorState))


def OpenElevatorDoors(e):
    eState = ElevatorState[e]
    return (not eState.doorsOpen
            and (any(CanServiceCall(e, call) for call in ActiveElevatorCalls)
                 or eState.floor in eState.buttonsPressed)
            and ElevatorState_next == {**ElevatorState, e: {**prior, "doorsOpen": True,
                                                            "buttonsPressed": prior.difference({eState.floor})}}
            and ActiveElevatorCalls_next == ActiveElevatorCalls.difference(
                {{"floor": eState.floor, "direction": eState.direction}})
            and unchanged(PersonState))


def EnterElevator(e):
    eState = ElevatorState[e]
    gettingOn = PeopleWaiting(eState.floor, eState.direction)
    destinations = {PersonState[p].destination for p in gettingOn}
    return (eState.doorsOpen
            and eState.direction != "Stationary"
            and gettingOn != set()
            and PersonState_next == {p: {**PersonState[p], "location": e} if p in gettingOn else PersonState[p]
                                     for p in Person}
            and ElevatorState_next == {**ElevatorState, e: {**prior, "buttonsPressed": prior | destinations}}
            and unchanged(ActiveElevatorCalls))


def ExitElevator(e):
    eState = ElevatorState[e]
    gettingOff = {p for p in Person if PersonState[p].location == e and PersonState[p].destination == eState.floor}
    return (eState.doorsOpen
            and gettingOff != set()
            and PersonState_next == {p: {**PersonState[p], "location": eState.floor, "waiting": False}
                                     if p in gettingOff else PersonState[p]
                                     for p in Person}
            and unchanged(ActiveElevatorCalls, ElevatorState))


def CloseElevatorDoors(e):
    eState = ElevatorState[e]
    return (not enabled(EnterElevator(e))
            and not enabled(ExitElevator(e))
            and eState.doorsOpen
            and ElevatorState_next == {**ElevatorState, e: {**prior, "doorsOpen": False}}
            and unchanged(PersonState, ActiveElevatorCalls))


def MoveElevator(e):
    eState = ElevatorState[e]
    nextFloor = eState.floor + 1 if eState.direction == "Up" else eState.floor - 1
    return (eState.direction != "Stationary"
            and not eState.doorsOpen
            and eState.floor not in eState.buttonsPressed
            and all(implies(CanServiceCall(e, call),
                            any(e != e2 and CanServiceCall(e2, call) for e2 in Elevator))
                    for call in ActiveElevatorCalls)
            and nextFloor in Floor
            and ElevatorState_next == {**ElevatorState, e: {**prior, "floor": nextFloor}}
            and unchanged(PersonState, ActiveElevatorCalls))


def StopElevator(e):
    eState = ElevatorState[e]
    nextFloor = eState.floor + 1 if eState.direction == "Up" else eState.floor - 1
    return (not enabled(OpenElevatorDoors(e))
            and not eState.doorsOpen
            and nextFloor not in Floor
            and ElevatorState_next == {**ElevatorState, e: {**prior, "direction": "Stationary"}}
            and unchanged(PersonState, ActiveElevatorCalls))


def Closest(c, candidates):
    return choose(e for e in candidates
                  if all(GetDistance(ElevatorState[e].floor, c.floor)
                         <= GetDistance(ElevatorState[e2].floor, c.floor)
                         for e2 in candidates))


def Sent(c, stationary, approaching):
    closest = Closest(c, stationary | approaching)
    return ({**ElevatorState, closest: {**prior, "floor": c.floor, "direction": c.direction}}
            if closest in stationary else ElevatorState)


def DispatchElevator(c):
    stationary = {e for e in Elevator if ElevatorState[e].direction == "Stationary"}
    approaching = {e for e in Elevator
                   if ElevatorState[e].direction == c.direction
                   and (ElevatorState[e].floor == c.floor
                        or GetDirection(ElevatorState[e].floor, c.floor) == c.direction)}
    return (c in ActiveElevatorCalls
            and stationary | approaching != set()
            and ElevatorState_next == Sent(c, stationary, approaching)
            and unchanged(PersonState, ActiveElevatorCalls))


def Init():
    return (PersonState in functions(Person, records(location=Floor, destination=Floor, waiting={False}))
            and ActiveElevatorCalls == set()
            and ElevatorState in functions(Elevator, records(floor=Floor, direction={"Stationary"},
                                                             doorsOpen={False}, buttonsPressed={set()})))


def Next():
    return (any(PickNewDestination(p) for p in Person)
            or any(CallElevator(p) for p in Person)
            or any(OpenElevatorDoors(e) for e in Elevator)
            or any(EnterElevator(e) for e in Elevator)
            or any(ExitElevator(e) for e in Elevator)
            or any(CloseElevatorDoors(e) for e in Elevator)
            or any(MoveElevator(e) for e in Elevator)
            or any(StopElevator(e) for e in Elevator)
            or any(DispatchElevator(c) for c in ElevatorCall))


def TemporalAssumptions():
    return (all(WF(Vars, CallElevator(p)) for p in Person)
            and all(WF(Vars, OpenElevatorDoors(e)) for e in Elevator)
            and all(WF(Vars, EnterElevator(e)) for e in Elevator)
            and all(WF(Vars, ExitElevator(e)) for e in Elevator)
            and all(SF(Vars, CloseElevatorDoors(e)) for e in Elevator)
            and all(SF(Vars, MoveElevator(e)) for e in Elevator)
            and all(WF(Vars, StopElevator(e)) for e in Elevator)
            and all(SF(Vars, DispatchElevator(c)) for c in ElevatorCall))


def Spec():
    return Init() and always(step(Next(), Vars)) and TemporalAssumptions()
