"""The N queens problem, as its PlusCal translation says it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/N-Queens/QueensPluscal.toolbox/FourQueens/QueensPluscal.tla
"""

from Naturals import *
from Sequences import *

N = Constant()
assume(N in Nat.difference({0}))


def Attacks(queens, i, j):
    return (queens[i] == queens[j]
            or queens[i] - queens[j] == i - j
            or queens[j] - queens[i] == i - j)


def IsSolution(queens):
    return all(not Attacks(queens, i, j)
               for i in range(1, Len(queens)) for j in range(i + 1, Len(queens) + 1))


Solutions = {queens for queens in functions(range(1, N + 1), range(1, N + 1)) if IsSolution(queens)}

todo = Variable()
sols = Variable()
pc = Variable()
vars_ = (todo, sols, pc)


def Init():
    return todo == {()} and sols == set() and pc == "nxtQ"


def Extend(queens):
    nxtQ = Len(queens) + 1
    cols = {c for c in range(1, N + 1)
            if not any(Attacks(Append(queens, c), i, nxtQ) for i in range(1, Len(queens) + 1))}
    exts = {Append(queens, c) for c in cols}
    return ((todo_next == todo.difference({queens}) and sols_next == sols | exts) if nxtQ == N else
            (todo_next == todo.difference({queens}) | exts and sols_next == sols))


def nxtQ():
    return (pc == "nxtQ"
            and ((any(Extend(queens) for queens in todo) and pc_next == "nxtQ") if todo != set() else
                 (pc_next == "Done" and unchanged(todo, sols))))


def Terminating():
    return pc == "Done" and unchanged(todo, sols, pc)


def Next():
    return nxtQ() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(pc == "Done")


def TypeInvariant():
    return (todo in subsets(Seq(range(1, N + 1))) and all(Len(s) < N for s in todo)
            and sols in subsets(Seq(range(1, N + 1))) and all(Len(s) == N for s in sols))


def Invariant():
    return sols.issubset(Solutions) and implies(todo == set(), Solutions.issubset(sols))


def NoSolutions():
    return sols == set()


def Liveness():
    return WF(vars_, nxtQ())


def LiveSpec():
    return Spec() and Liveness()
