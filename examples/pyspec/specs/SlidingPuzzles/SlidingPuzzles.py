"""SlidingPuzzles (the Klotski puzzle) of tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SlidingPuzzles/SlidingPuzzles.tla
"""

from Integers import *

board = Variable()

W = 4
H = 5
Pos = product(range(0, W), range(0, H))
Piece = subsets(Pos)

Klotski = {{(0, 0), (0, 1)},
           {(1, 0), (2, 0), (1, 1), (2, 1)},
           {(3, 0), (3, 1)}, {(0, 2), (0, 3)},
           {(1, 2), (2, 2)}, {(3, 2), (3, 3)},
           {(1, 3)}, {(2, 3)}, {(0, 4)}, {(3, 4)}}


def KlotskiGoal():
    return {(1, 3), (1, 4), (2, 3), (2, 4)} not in board


def ChooseOne(S, P):
    return choose(x for x in S if P(x) and all(implies(P(y), y == x) for y in S))


def TypeOK():
    return board in subsets(Piece)


# the unit vectors from p that lead to an empty position
def dir_(p, es):
    directions = {(1, 0), (0, 1), (-1, 0), (0, -1)}
    return {d for d in directions
            if (p[1] + d[1], p[2] + d[2]) in Pos and (p[1] + d[1], p[2] + d[2]) not in es}


# the piece at p + d, before and after it moves by -d
def move(p, d):
    s = (p[1] + d[1], p[2] + d[2])
    pc = ChooseOne(board, lambda pc: s in pc)
    return (pc, {(q[1] - d[1], q[2] - d[2]) for q in pc})


# the boards after a piece moves to the free position e
def update(e, es):
    dirs = dir_(e, es)
    moved = {move(e, d) for d in dirs}
    free = {(pc, m) for pc, m in moved
            if m & union(board.difference({pc})) == set() and all(p in Pos for p in m)}
    return {board.difference({pc}) | {m} for pc, m in free}


def Init():
    return board == Klotski


def Next():
    empty = Pos.difference(union(board))
    return any(board_next in update(e, empty) for e in empty)
