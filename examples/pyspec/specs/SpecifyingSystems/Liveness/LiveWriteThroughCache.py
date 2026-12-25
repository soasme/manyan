"""A write-through cache with fairness, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/Liveness/LiveWriteThroughCache.tla
"""

from WriteThroughCacheInstanced import *

vars_ = (memInt, wmem, buf, ctl, cache, memQ)


def QCond():
    return Len(memQ) == QLen or any(memQ[i][2].op == "Rd" for i in range(1, Len(memQ) + 1))


def Liveness():
    return (all(WF(vars_, Rsp(p) or DoRd(p)) and SF(vars_, RdMiss(p) or DoWr(p)) for p in Proc)
            and WF(vars_, (QCond() and MemQWr()) or MemQRd()))


def LSpec():
    return Spec() and Liveness()
