"""MultiPaxos with its symmetry, types and linearizability, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MultiPaxos-SMR/MultiPaxos_MC.tla
"""

from MultiPaxos import *


def ConditionalPerm(set_):
    return Permutations(set_) if Cardinality(set_) > 1 else set()


def SymmetricPerms():
    return ConditionalPerm(Replicas) | ConditionalPerm(Writes) | ConditionalPerm(Reads)


ConstMaxBallot = 2


def TypeOK():
    return (all(m in Messages for m in msgs)
            and all(node[s] in NodeStates for s in Replicas)
            and Len(pending) <= NumCommands
            and Cardinality(Range(pending)) == Len(pending)
            and all(c in Commands for c in Range(pending))
            and Len(observed) <= 2 * NumCommands
            and Cardinality(Range(observed)) == Len(observed)
            and Cardinality(reqsMade()) >= Cardinality(acksRecv())
            and all(e in ClientEvents for e in Range(observed)))


def ReqPosOfCmd(c):
    return choose(i for i in range(1, Len(observed) + 1) if observed[i].type == "Req" and observed[i].cmd == c)


def AckPosOfCmd(c):
    return choose(i for i in range(1, Len(observed) + 1) if observed[i].type == "Ack" and observed[i].cmd == c)


def ResultOfCmd(c):
    return observed[AckPosOfCmd(c)].val


def OrderIdxOfCmd(order, c):
    return choose(j for j in range(1, Len(order) + 1) if order[j] == c)


def LastWriteBefore(order, j):
    k = choose(k for k in range(0, j)
               if (k == 0 or order[k] in Writes) and all(order[l] in Reads for l in range(k + 1, j)))
    return "nil" if k == 0 else order[k]


def IsLinearOrder(order):
    return ({order[j] for j in range(1, Len(order) + 1)} == Commands
            and all(ResultOfCmd(order[j]) == LastWriteBefore(order, j) for j in range(1, Len(order) + 1)))


def ObeysRealTime(order):
    return all(implies(AckPosOfCmd(c1) < ReqPosOfCmd(c2), OrderIdxOfCmd(order, c1) < OrderIdxOfCmd(order, c2))
               for c1 in Commands for c2 in Commands)


def Linearizability():
    return implies(terminated(),
                   any(IsLinearOrder(order) and ObeysRealTime(order)
                       for order in functions(range(1, NumCommands + 1), Commands)))
