"""The Boyer-Moore majority vote.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Majority/Majority.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *
from Sequences import *
from FiniteSets import *

Value = Constant()

assume(Value != set())

seq = Variable()
i = Variable()
cand = Variable()
cnt = Variable()
vars = (seq, i, cand, cnt)


def TypeOK():
    return seq in Seq(Value) and i in range(1, Len(seq) + 1 + 1) and cand in Value and cnt in Nat


def Init():
    return seq in Seq(Value) and i == 1 and cand in Value and cnt == 0


def Next():
    return (i <= Len(seq)
            and i_next == i + 1 and seq_next == seq
            and (cnt == 0 and cand_next == seq[i] and cnt_next == 1
                 or cnt != 0 and cand == seq[i] and cand_next == cand and cnt_next == cnt + 1
                 or cnt != 0 and cand != seq[i] and cand_next == cand and cnt_next == cnt - 1))


def Spec():
    return Init() and always(step(Next(), vars)) and WF(vars, Next())


def PositionsBefore(v, j):
    return {k for k in range(1, j - 1 + 1) if seq[k] == v}


def OccurrencesBefore(v, j):
    return Cardinality(PositionsBefore(v, j))


def Occurrences(x):
    return OccurrencesBefore(x, Len(seq) + 1)


def Correct():
    return implies(i > Len(seq), all(implies(2 * Occurrences(v) > Len(seq), v == cand) for v in Value))


def Inv():
    return (cnt <= OccurrencesBefore(cand, i)
            and 2 * (OccurrencesBefore(cand, i) - cnt) <= i - 1 - cnt
            and all(2 * OccurrencesBefore(v, i) <= i - 1 - cnt for v in Value.difference({cand})))
