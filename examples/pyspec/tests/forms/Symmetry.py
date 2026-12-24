"""Workers that are all alike, under SYMMETRY, VIEW and both constraints."""

from Naturals import *
from FiniteSets import *
from TLC import *

Worker = Constant()
busy = Variable()
served = Variable()


def Init():
    return busy == set() and served == 0


def Take(w):
    return w not in busy and busy_next == busy | {w} and unchanged(served)


def Leave(w):
    return w in busy and busy_next == busy.difference({w}) and served_next == served + 1


def Next():
    return any(Take(w) or Leave(w) for w in Worker)


def Alike():
    return Permutations(Worker)


def Seen():
    return (busy, served % 3)


def Few():
    return served <= 5


def OneAtATime():
    return Cardinality(busy_next) <= Cardinality(busy) + 1 and served_next <= served + 1


def Shown():
    return {"idle": Cardinality(Worker.difference(busy)), "served": served}


def NotAll():
    return busy != Worker or served < 2
