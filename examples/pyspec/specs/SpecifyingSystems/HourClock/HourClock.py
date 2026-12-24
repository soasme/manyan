"""An hour clock.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/HourClock/HourClock.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

hr = Variable()


def HCini():
    return hr in range(1, 13)


def HCnxt():
    return hr_next == (hr + 1 if hr != 12 else 1)


def HC():
    return HCini() and always(step(HCnxt(), hr))
