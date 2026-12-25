"""The puzzle of the prisoners and two switches, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Prisoners/Prisoners.tla
"""

from Naturals import *
from FiniteSets import *

Prisoner = Constant()
Counter = Constant()

assume(Counter in Prisoner and Cardinality(Prisoner) > 1)

OtherPrisoner = Prisoner.difference({Counter})

switchAUp = Variable()
switchBUp = Variable()
timesSwitched = Variable()
count = Variable()
vars_ = (switchAUp, switchBUp, timesSwitched, count)


def TypeOK():
    return (switchAUp in BOOLEAN
            and switchBUp in BOOLEAN
            and timesSwitched in functions(OtherPrisoner, range(0, 3))
            and count in range(0, 2 * Cardinality(Prisoner) - 1 + 1))


def Init():
    return (switchAUp in BOOLEAN
            and switchBUp in BOOLEAN
            and timesSwitched == {i: 0 for i in OtherPrisoner}
            and count == 0)


def Done():
    return count == 2 * (Cardinality(Prisoner) - 1)


def NonCounterStep(i):
    return (((switchAUp_next == True and timesSwitched_next == {**timesSwitched, i: prior + 1}
              and unchanged(switchBUp))
             if not switchAUp and timesSwitched[i] < 2 else
             (switchBUp_next == (not switchBUp) and unchanged(switchAUp, timesSwitched)))
            and unchanged(count))


def CounterStep():
    return (((switchAUp_next == False and unchanged(switchBUp) and count_next == count + 1)
             if switchAUp else
             (switchBUp_next == (not switchBUp) and unchanged(switchAUp, count)))
            and unchanged(timesSwitched))


def Next():
    return CounterStep() or any(NonCounterStep(i) for i in OtherPrisoner)


def Fairness():
    return WF(vars_, CounterStep()) and all(WF(vars_, NonCounterStep(i)) for i in OtherPrisoner)


def Spec():
    return Init() and always(step(Next(), vars_)) and Fairness()


def Safety():
    return always(implies(Done(), all(timesSwitched[i] > 0 for i in Prisoner.difference({Counter}))))


def Liveness():
    return eventually(Done())


def Switched(S):
    p = choose(pr for pr in S)
    return 0 if S == set() else timesSwitched[p] + Switched(S.difference({p}))


def CountInvariant():
    totalSwitched = Switched(OtherPrisoner)
    oneIfUp = 1 if switchAUp else 0
    return count in {totalSwitched - oneIfUp, totalSwitched - oneIfUp + 1}
