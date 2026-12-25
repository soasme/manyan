"""The same with a regular register, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TeachingConcurrency/SimpleRegular.tla
"""

from Integers import *

N = Constant()
assume(N in Nat and N > 0)

x = Variable()
y = Variable()
pc = Variable()
vars_ = (x, y, pc)

ProcSet = range(0, N - 1 + 1)


def Init():
    return (x == {i: {0} for i in range(0, N - 1 + 1)}
            and y == {i: 0 for i in range(0, N - 1 + 1)}
            and pc == {self: "a1" for self in ProcSet})


def a1(self):
    return pc[self] == "a1" and x_next == {**x, self: {0, 1}} and pc_next == {**pc, self: "a2"} and y_next == y


def a2(self):
    return pc[self] == "a2" and x_next == {**x, self: {1}} and pc_next == {**pc, self: "b"} and y_next == y


def b(self):
    return (pc[self] == "b" and any(y_next == {**y, self: v} for v in x[(self - 1) % N])
            and pc_next == {**pc, self: "Done"} and x_next == x)


def proc(self):
    return a1(self) or a2(self) or b(self)


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(x, y, pc)


def Next():
    return any(proc(self) for self in range(0, N - 1 + 1)) or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))


def PCorrect():
    return implies(all(pc[i] == "Done" for i in range(0, N - 1 + 1)),
                   any(y[i] == 1 for i in range(0, N - 1 + 1)))


def TypeOK():
    return (x in functions(range(0, N - 1 + 1), (subsets({0, 1})).difference({set()}))
            and y in functions(range(0, N - 1 + 1), {0, 1})
            and pc in functions(range(0, N - 1 + 1), {"a1", "a2", "b", "Done"}))


def Inv():
    return (TypeOK()
            and all(implies(pc[i] in {"b", "Done"}, x[i] == {1}) for i in range(0, N - 1 + 1))
            and (any(pc[i] != "Done" for i in range(0, N - 1 + 1))
                 or any(y[i] == 1 for i in range(0, N - 1 + 1))))
