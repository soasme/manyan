"""A spanning tree grown from the root by messages, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/spanning/spanning.tla
"""

from Integers import *

Proc = Constant()
NoPrnt = Constant()
root = Constant()
nbrs = Constant()

assume(NoPrnt not in Proc and nbrs.issubset(product(Proc, Proc)))

prnt = Variable()
rpt = Variable()
msg = Variable()
vars_ = (prnt, rpt, msg)


def Init():
    return prnt == {i: NoPrnt for i in Proc} and rpt == {i: False for i in Proc} and msg == set()


def CanSend(i, j):
    return (i, j) in nbrs and (i == root or prnt[i] != NoPrnt)


def Update(i, j):
    return prnt_next == {**prnt, i: j} and unchanged(rpt, msg)


def Send(i):
    return any(CanSend(i, k) and (i, k) not in msg
               and msg_next == msg | {(i, k)}
               and unchanged(prnt, rpt)
               for k in Proc)


def Parent(i):
    return (prnt[i] != NoPrnt and not rpt[i]
            and rpt_next == {**rpt, i: True}
            and unchanged(msg, prnt))


def Next():
    return any(Update(i, j) if i != root and prnt[i] == NoPrnt and (j, i) in msg else
               (Send(i) or Parent(i) or unchanged(prnt, msg, rpt))
               for i in Proc for j in Proc)


def Spec():
    return (Init() and always(step(Next(), vars_))
            and WF(vars_, any(Update(i, j) if i != root and prnt[i] == NoPrnt and (j, i) in msg else
                              (Send(i) or Parent(i) or unchanged(prnt, msg, rpt))
                              for i in Proc for j in Proc)))


def TypeOK():
    return (all(prnt[i] == NoPrnt or (i, prnt[i]) in nbrs for i in Proc)
            and rpt in functions(Proc, BOOLEAN)
            and msg.issubset(product(Proc, Proc)))


def Termination():
    return eventually(all(i == root or (prnt[i] != NoPrnt and (i, prnt[i]) in nbrs) for i in Proc))


def OneParent():
    return always(step(all(implies(prnt[i] != NoPrnt, prnt[i] == prnt_next[i]) for i in Proc), vars_))


def SntMsg():
    return all(implies(i != root and prnt[i] == NoPrnt, all((i, j) not in msg for j in Proc)) for i in Proc)
