"""The hour clock that must tick about once an hour, with a bounded time, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/RealTime/MCRealTimeHourClock.tla
"""

from Naturals import *
from HourClock import *

now = Variable()
Rho = Constant()
MaxReal = Constant()
SecondsPerHour = Constant()

Real = range(0, MaxReal + 1)
assume(Rho in Real and Rho > 0)

t = Variable()


def TNext():
    return t_next == (0 if HCnxt() else t + (now_next - now))


def IsTimer():
    return t == 0 and always(step(TNext(), (t, hr, now)))


def MaxTime():
    return always(t <= SecondsPerHour + Rho)


def MinTime():
    return always(step(implies(HCnxt(), t >= SecondsPerHour - Rho), hr))


def HCTime():
    return IsTimer() and MaxTime() and MinTime()


def NowNext():
    return now_next in {r for r in Real if r > now} and unchanged(hr)


def BigNext():
    return (step(NowNext(), now)
            and step(HCnxt(), hr)
            and TNext()
            and implies(HCnxt(), t >= SecondsPerHour - Rho)
            and t_next <= SecondsPerHour + Rho)


def BigInit():
    return HCini() and t == 0 and now in Real


def Fairness():
    return all(WF(now, NowNext() and now_next > r) for r in Real)


def NonZeno():
    return all(eventually(now >= r) for r in Real)


def ImpliedTemporal():
    return all(always(eventually(hr == h)) for h in range(1, 13))


def RT():
    return (now in Real
            and always(step(NowNext(), now))
            and all(WF(now, NowNext() and now_next > r) for r in Real))


def ErrorTemporal():
    return always(implies(now != 4, eventually(always(now != 4))))
