"""Stones that weigh every weight on a balance, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CarTalkPuzzle/CarTalkPuzzle.tla
"""

from Integers import *

N = Constant()
P = Constant()


def Sum(f, S):
    x = choose(x for x in S if True)
    return 0 if S == set() else f[x] + Sum(f, S.difference({x}))


Break = {B for B in functions(range(1, P + 1), range(1, N + 1))
         if Sum(B, range(1, P + 1)) == N
         and all(B[i] <= B[j] for i in range(1, P + 1) for j in range(i + 1, P + 1))}


def IsRepresentation(w, B, S, T):
    return S & T == set() and w + Sum(B, S) == Sum(B, T)


def IsSolution(B):
    return all(any(IsRepresentation(w, B, S, T) for S in subsets(range(1, P + 1)) for T in subsets(range(1, P + 1)))
               for w in range(1, N + 1))


AllSolutions = {B for B in Break if IsSolution(B)}


def PiecesFor(w, B):
    return choose(ST for ST in product(subsets(range(1, P + 1)), subsets(range(1, P + 1)))
                  if IsRepresentation(w, B, ST[1], ST[2]))


def Image(S, B):
    return {B[x] for x in S}


def SolutionFor(w, B):
    return (w, Image(PiecesFor(w, B)[1], B), Image(PiecesFor(w, B)[2], B))


ExpandSolutions = {{w: SolutionFor(w, B) for w in range(1, N + 1)} for B in AllSolutions}
