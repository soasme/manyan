"""The N queens problem, solved by placing queens row by row, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/N-Queens/Queens.toolbox/FourQueens/Queens.tla
"""

from Naturals import *
from Sequences import *

N = Constant()  # the number of queens and the size of the board
assume(N in Nat.difference({0}))


def Attacks(queens, i, j):
    return (queens[i] == queens[j]  # same column
            or queens[i] - queens[j] == i - j  # first diagonal
            or queens[j] - queens[i] == i - j)  # second diagonal


def IsSolution(queens):
    return all(not Attacks(queens, i, j)
               for i in range(1, Len(queens)) for j in range(i + 1, Len(queens) + 1))


Solutions = {queens for queens in functions(range(1, N + 1), range(1, N + 1)) if IsSolution(queens)}

todo = Variable()  # partial solutions
sols = Variable()  # full solutions found so far


def Init():
    return todo == {()} and sols == set()


def Extend(queens):
    nxtQ = Len(queens) + 1
    cols = {c for c in range(1, N + 1)
            if not any(Attacks(Append(queens, c), i, nxtQ) for i in range(1, Len(queens) + 1))}
    exts = {Append(queens, c) for c in cols}
    return ((todo_next == todo.difference({queens}) and sols_next == sols | exts) if nxtQ == N else
            (todo_next == todo.difference({queens}) | exts and sols_next == sols))


def PlaceQueen():
    return any(Extend(queens) for queens in todo)


vars_ = (todo, sols)


def Spec():
    return Init() and always(step(PlaceQueen(), vars_)) and WF(vars_, PlaceQueen())


def TypeInvariant():
    return (todo in subsets(Seq(range(1, N + 1))) and all(Len(s) < N for s in todo)
            and sols in subsets(Seq(range(1, N + 1))) and all(Len(s) == N for s in sols))


def Invariant():
    return sols.issubset(Solutions) and implies(todo == set(), Solutions.issubset(sols))


def Termination():
    return eventually(todo == set())


# that no solution is ever computed, so that TLC shows one
def NoSolutions():
    return sols == set()
