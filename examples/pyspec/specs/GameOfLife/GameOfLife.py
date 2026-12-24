"""Conway's game of life, from every board.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/GameOfLife/GameOfLife.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *

N = Constant()
grid = Variable()

assume(N in Nat)

vars = grid


def Sum(f, S):
    x = choose(x for x in S)
    return 0 if S == set() else f[x] + Sum(f, S.difference({x}))


Pos = {(x, y) for x in range(1, N + 1) for y in range(1, N + 1)}


def TypeOK():
    return grid in functions(Pos, BOOLEAN)


sc = {(x, y): case((x == 0 or y == 0 or x > N or y > N or not grid[x, y], 0), other=1)
      for x, y in product(range(0, N + 1 + 1), range(0, N + 1 + 1))}


def score(p):
    nbrs = {x for x in product({-1, 0, 1}, {-1, 0, 1}) if x != (0, 0)}
    points = {(p[1] + x, p[2] + y) for x, y in nbrs}
    return Sum(sc, points)


def Init():
    return grid in functions(Pos, BOOLEAN)


def Next():
    return grid_next == {p: True if grid[p] and score(p) in {2, 3} or not grid[p] and score(p) == 3 else False
                         for p in Pos}


def Spec():
    return Init() and always(step(Next(), vars))
