"""The hour clock again, with % in place of IF.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/HourClock/HourClock2.tla
(MIT, see specs/LICENSE.md)."""

from HourClock import *


def HCnxt2():
    return hr_next == (hr % 12) + 1


def HC2():
    return HCini() and always(step(HCnxt2(), hr))
