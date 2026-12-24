"""A step counter that Modules extends."""

from Naturals import *

steps = Variable()
Max = 5


def Tick():
    return steps < Max and steps_next == steps + 1
