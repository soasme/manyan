"""The hour clock, which must tick.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/Liveness/LiveHourClock.tla
(MIT, see specs/LICENSE.md)."""

from HourClock import *


def LSpec():
    return HC() and WF(hr, HCnxt())


def AlwaysTick():
    return always(eventually(angle(HCnxt(), hr)))


def AllTimes():
    return all(always(eventually(hr == n)) for n in range(1, 13))


def TypeInvariance():
    return always(HCini())
