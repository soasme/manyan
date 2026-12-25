"""The bakery algorithm, as PlusCal translates it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Bakery-Boulangerie/Bakery.tla
"""

from Naturals import *

N = Constant()
assume(N in Nat)
Procs = range(1, N + 1)


def prec(a, b):
    return a[1] < b[1] or a[1] == b[1] and a[2] < b[2]


num = Variable()
flag = Variable()
pc = Variable()
unchecked = Variable()
max = Variable()
nxt = Variable()
vars_ = (num, flag, pc, unchecked, max, nxt)
ProcSet = Procs


def Init():
    return (num == {i: 0 for i in Procs}
            and flag == {i: False for i in Procs}
            and unchecked == {self: set() for self in Procs}
            and max == {self: 0 for self in Procs}
            and nxt == {self: 1 for self in Procs}
            and pc == {self: "ncs" for self in ProcSet})


def ncs(self):
    return pc[self] == "ncs" and pc_next == {**pc, self: "e1"} and unchanged(num, flag, unchecked, max, nxt)


def e1(self):
    return (pc[self] == "e1"
            and (flag_next == {**flag, self: not flag[self]} and pc_next == {**pc, self: "e1"} and unchanged(unchecked, max)
                 or flag_next == {**flag, self: True}
                 and unchecked_next == {**unchecked, self: Procs.difference({self})}
                 and max_next == {**max, self: 0}
                 and pc_next == {**pc, self: "e2"})
            and unchanged(num, nxt))


def e2(self):
    return (pc[self] == "e2"
            and (any(unchecked_next == {**unchecked, self: unchecked[self].difference({i})}
                     and (max_next == {**max, self: num[i]} if num[i] > max[self] else True and max_next == max)
                     for i in unchecked[self])
                 and pc_next == {**pc, self: "e2"}
                 if unchecked[self] != set() else
                 pc_next == {**pc, self: "e3"} and unchanged(unchecked, max))
            and unchanged(num, flag, nxt))


def e3(self):
    return (pc[self] == "e3"
            and (any(num_next == {**num, self: k} for k in Nat) and pc_next == {**pc, self: "e3"}
                 or any(num_next == {**num, self: i} for i in {j for j in Nat if j > max[self]})
                 and pc_next == {**pc, self: "e4"})
            and unchanged(flag, unchecked, max, nxt))


def e4(self):
    return (pc[self] == "e4"
            and (flag_next == {**flag, self: not flag[self]} and pc_next == {**pc, self: "e4"} and unchanged(unchecked)
                 or flag_next == {**flag, self: False}
                 and unchecked_next == {**unchecked, self: Procs.difference({self})}
                 and pc_next == {**pc, self: "w1"})
            and unchanged(num, max, nxt))


def w1(self):
    return (pc[self] == "w1"
            and (any(nxt_next == {**nxt, self: i} for i in unchecked[self])
                 and not flag[nxt_next[self]]
                 and pc_next == {**pc, self: "w2"}
                 if unchecked[self] != set() else
                 pc_next == {**pc, self: "cs"} and nxt_next == nxt)
            and unchanged(num, flag, unchecked, max))


def w2(self):
    return (pc[self] == "w2"
            and (num[nxt[self]] == 0 or prec((num[self], self), (num[nxt[self]], nxt[self])))
            and unchecked_next == {**unchecked, self: unchecked[self].difference({nxt[self]})}
            and pc_next == {**pc, self: "w1"}
            and unchanged(num, flag, max, nxt))


def cs(self):
    return pc[self] == "cs" and True and pc_next == {**pc, self: "exit"} and unchanged(num, flag, unchecked, max, nxt)


def exit(self):
    return (pc[self] == "exit"
            and (any(num_next == {**num, self: k} for k in Nat) and pc_next == {**pc, self: "exit"}
                 or num_next == {**num, self: 0} and pc_next == {**pc, self: "ncs"})
            and unchanged(flag, unchecked, max, nxt))


def p(self):
    return (ncs(self) or e1(self) or e2(self) or e3(self) or e4(self)
            or w1(self) or w2(self) or cs(self) or exit(self))


def Next():
    return any(p(self) for self in Procs)


def Spec():
    return (Init() and always(step(Next(), vars_))
            and all(WF(vars_, pc[self] != "ncs" and p(self)) for self in Procs))


def MutualExclusion():
    return all(implies(i != j, not (pc[i] == "cs" and pc[j] == "cs")) for i in Procs for j in Procs)


def TypeOK():
    return (num in functions(Procs, Nat)
            and flag in functions(Procs, BOOLEAN)
            and unchecked in functions(Procs, subsets(Procs))
            and max in functions(Procs, Nat)
            and nxt in functions(Procs, Procs)
            and pc in functions(Procs, {"ncs", "e1", "e2", "e3", "e4", "w1", "w2", "cs", "exit"}))


def Before(i, j):
    return (num[i] > 0
            and (pc[j] in {"ncs", "e1", "exit"}
                 or pc[j] == "e2" and (i in unchecked[j] or max[j] >= num[i])
                 or pc[j] == "e3" and max[j] >= num[i]
                 or (pc[j] in {"e4", "w1", "w2"}
                     and prec((num[i], i), (num[j], j))
                     and implies(pc[j] in {"w1", "w2"}, i in unchecked[j]))))


def IInv():
    return all(implies(pc[i] in {"e4", "w1", "w2", "cs"}, num[i] != 0)
               and implies(pc[i] in {"e2", "e3"}, flag[i])
               and implies(pc[i] == "w2", nxt[i] != i)
               and implies(pc[i] in {"w1", "w2"}, i not in unchecked[i])
               and implies(pc[i] in {"w1", "w2"},
                           all(Before(i, j) for j in Procs.difference(unchecked[i]).difference({i})))
               and implies(pc[i] == "w2"
                           and (pc[nxt[i]] == "e2" and i not in unchecked[nxt[i]] or pc[nxt[i]] == "e3"),
                           max[nxt[i]] >= num[i])
               and implies(pc[i] == "cs", all(Before(i, j) for j in Procs.difference({i})))
               for i in Procs)


def Inv():
    return TypeOK() and IInv()


def Trying(i):
    return pc[i] == "e1"


def InCS(i):
    return pc[i] == "cs"


def DeadlockFree():
    return leads_to(any(Trying(i) for i in Procs), any(InCS(i) for i in Procs))


def StarvationFree():
    return all(leads_to(Trying(i), InCS(i)) for i in Procs)


def ISpec():
    return Inv() and always(step(Next(), vars_))
