"""Two processes share a lock. At most one is in the critical section."""

from Integers import *

Processes = Constant({1, 2})
locked = Variable()
critical = Variable()


def Init():
    return locked == False and critical == set()


def Enter(p):
    return not locked and locked_next == True and critical_next == {q for q in Processes if q == p or q in critical}


def Leave(p):
    return (p in critical and locked_next == False
            and critical_next == {q for q in critical if q != p})


def Next():
    return any(Enter(p) or Leave(p) for p in Processes)


@invariant
def MutualExclusion():
    return all(p == q for p in critical for q in critical)
