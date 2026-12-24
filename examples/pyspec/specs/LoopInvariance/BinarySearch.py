"""Binary search, as its PlusCal translation says it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LoopInvariance/BinarySearch.tla
"""

from Integers import *
from Sequences import *

Values = Constant()
assume(Values.issubset(Int))

SortedSeqs = {ss for ss in Seq(Values)
              if all(implies(i < j, ss[i] <= ss[j])
                     for i in range(1, Len(ss) + 1) for j in range(1, Len(ss) + 1))}

seq = Variable()
val = Variable()
low = Variable()
high = Variable()
result = Variable()
pc = Variable()

vars_ = (seq, val, low, high, result, pc)


def Init():
    return (seq in SortedSeqs
            and val in Values
            and low == 1
            and high == Len(seq)
            and result == 0
            and pc == "a")


def Probe():
    mid = (low + high) // 2
    mval = seq[mid]
    return ((result_next == mid and unchanged(low, high)) if mval == val else
            (((high_next == mid - 1 and low_next == low) if val < mval else
              (low_next == mid + 1 and high_next == high))
             and unchanged(result)))


def a():
    return (pc == "a"
            and ((Probe() and pc_next == "a") if low <= high and result == 0 else
                 (pc_next == "Done" and unchanged(low, high, result)))
            and unchanged(seq, val))


def Terminating():
    return pc == "Done" and unchanged(seq, val, low, high, result, pc)


def Next():
    return a() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def Termination():
    return eventually(pc == "Done")


def resultCorrect():
    return implies(pc == "Done",
                   seq[result] == val if any(seq[i] == val for i in range(1, Len(seq) + 1)) else result == 0)


def TypeOK():
    return (seq in SortedSeqs
            and val in Values
            and low in range(1, Len(seq) + 1 + 1)
            and high in range(0, Len(seq) + 1)
            and result in range(0, Len(seq) + 1)
            and pc in {"a", "Done"})


def Inv():
    return (TypeOK()
            and implies(result != 0, Len(seq) > 0 and seq[result] == val)
            and implies(pc == "a",
                        any(seq[i] == val for i in range(low, high + 1))
                        if any(seq[i] == val for i in range(1, Len(seq) + 1)) else result == 0)
            and implies(pc == "Done", result != 0 or all(seq[i] != val for i in range(1, Len(seq) + 1))))
