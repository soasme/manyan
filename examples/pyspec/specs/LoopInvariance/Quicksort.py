"""Quicksort, partitioning its intervals in any order, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LoopInvariance/Quicksort.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *

Values = Constant()
assume(Values.issubset(Int))


def Automorphisms(S):
    return {f for f in functions(S, S) if all(any(f[x] == y for x in S) for y in S)}


# f ** g of the original
def Composed(f, g):
    return {x: f[g[x]] for x in domain(g)}


def PermsOf(s):
    return {Composed(s, f) for f in Automorphisms(domain(s))}


def Max(S):
    return choose(x for x in S if all(x >= y for y in S))


def Min(S):
    return choose(x for x in S if all(x <= y for y in S))


def Partitions(I, p, s):
    return {t for t in PermsOf(s)
            if all(t[i] == s[i] for i in range(1, Len(s) + 1).difference(I))
            and all(any(t[i] == s[j] for j in I) for i in I)
            and all(implies(i <= p and p < j, t[i] <= t[j]) for i in I for j in I)}


pc = Variable()
seq = Variable()
seq0 = Variable()
U = Variable()
vars_ = (pc, seq, seq0, U)


def Init():
    return (seq in Seq(Values).difference({()})
            and seq0 == seq
            and U == {range(1, Len(seq) + 1)}
            and pc == "a")


def Partition(I, p):
    I1 = range(Min(I), p + 1)
    I2 = range(p + 1, Max(I) + 1)
    return any(seq_next == newseq and U_next == U.difference({I}) | {I1, I2} for newseq in Partitions(I, p, seq))


def a():
    return (pc == "a"
            and (any(U_next == U.difference({I}) and seq_next == seq
                     if Cardinality(I) == 1 else
                     any(Partition(I, p) for p in range(Min(I), Max(I) - 1 + 1))
                     for I in U)
                 and pc_next == "a"
                 if U != set() else
                 pc_next == "Done" and unchanged(seq, U))
            and seq0_next == seq0)


def Terminating():
    return pc == "Done" and unchanged(vars_)


def Next():
    return a() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def Termination():
    return eventually(pc == "Done")


def PCorrect():
    return implies(pc == "Done",
                   seq in PermsOf(seq0)
                   and all(implies(p < q, seq[p] <= seq[q])
                           for p in range(1, Len(seq) + 1) for q in range(1, Len(seq) + 1)))


UV = U | {{i} for i in range(1, Len(seq) + 1).difference(union(U))}

DomainPartitions = {DP for DP in subsets(subsets(range(1, Len(seq0) + 1)))
                    if union(DP) == range(1, Len(seq0) + 1)
                    and all(any(I == range(mn, mx + 1)
                                for mn in range(1, Len(seq0) + 1) for mx in range(1, Len(seq0) + 1))
                            for I in DP)
                    and all(implies(I != J, I & J == set()) for I in DP for J in DP)}


def RelSorted(I, J):
    return all(implies(i < j, seq[i] <= seq[j]) for i in I for j in J)


def TypeOK():
    return (seq in Seq(Values).difference({()})
            and seq0 in Seq(Values).difference({()})
            and U in subsets(subsets(range(1, Len(seq0) + 1)).difference({set()}))
            and pc in {"a", "Done"})


def Inv():
    return (TypeOK()
            and implies(pc == "Done", U == set())
            and UV in DomainPartitions
            and seq in PermsOf(seq0)
            and union(UV) == range(1, Len(seq0) + 1)
            and all(implies(I != J, RelSorted(I, J)) for I in UV for J in UV))
