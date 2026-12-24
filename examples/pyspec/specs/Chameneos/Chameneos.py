"""Chameneos meet and change colour.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Chameneos/Chameneos.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *


def Sum(f, S):
    x = choose(x for x in S)
    return 0 if S == set() else f[x] + Sum(f, S.difference({x}))


Color = {"blue", "red", "yellow"}
Faded = choose(lambda c: c not in Color)


def Complement(c1, c2):
    return c1 if c1 == c2 else choose(cid for cid in Color.difference({c1, c2}))


N = Constant()
M = Constant()

assume(N in Nat.difference({0}) and M in Nat.difference({0}))

chameneoses = Variable()
meetingPlace = Variable()
numMeetings = Variable()
vars = (chameneoses, meetingPlace, numMeetings)
ChameneosID = range(1, M + 1)
MeetingPlaceEmpty = choose(lambda e: e not in ChameneosID)


def TypeOK():
    return (chameneoses in functions(ChameneosID, product(Color | {Faded}, range(0, N + 1)))
            and meetingPlace in ChameneosID | {MeetingPlaceEmpty})


def Init():
    return (chameneoses in functions(ChameneosID, product(Color, {0}))
            and meetingPlace == MeetingPlaceEmpty
            and numMeetings == 0)


def Meet(cid):
    def newColor():
        return Complement(chameneoses[cid][1], chameneoses[meetingPlace][1])

    return ((meetingPlace_next == cid and unchanged(chameneoses, numMeetings)
             if numMeetings < N else
             chameneoses_next == {**chameneoses, cid: (Faded, prior[2])} and unchanged(meetingPlace, numMeetings))
            if meetingPlace == MeetingPlaceEmpty else
            meetingPlace != cid
            and meetingPlace_next == MeetingPlaceEmpty
            and chameneoses_next == {**chameneoses, cid: (newColor(), prior[2] + 1),
                                     meetingPlace: (newColor(), prior[2] + 1)}
            and numMeetings_next == numMeetings + 1)


def Next():
    return any(Meet(c) for c in {x for x in ChameneosID if chameneoses[x][1] != Faded})


def Spec():
    return Init() and always(step(Next(), vars))


def SumMet():
    f = {c: chameneoses[c][2] for c in ChameneosID}
    return implies(numMeetings == N, Sum(f, ChameneosID) == 2 * N)
