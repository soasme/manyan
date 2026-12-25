"""The linearizable memory with fairness, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/Liveness/LiveInternalMemory.tla
"""

from InternalMemory import *

vars_ = (memInt, mem, ctl, buf)


def Liveness():
    return all(WF(vars_, Do(p)) and WF(vars_, Rsp(p)) for p in Proc)


def Liveness2():
    return all(WF(vars_, Do(p) or Rsp(p)) for p in Proc)


def LISpec():
    return ISpec() and Liveness2()


def LivenessProperty():
    return all(leads_to(ctl[p] == "busy", ctl[p] == "rdy") for p in Proc)
