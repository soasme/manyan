"""Missionaries and cannibals cross a river, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MissionariesAndCannibals/MissionariesAndCannibals.tla
"""

from Integers import *
from FiniteSets import *

Missionaries = Constant()
Cannibals = Constant()

bank_of_boat = Variable()
who_is_on_bank = Variable()


def TypeOK():
    return (bank_of_boat in {"E", "W"}
            and who_is_on_bank in functions({"E", "W"}, subsets(Cannibals | Missionaries)))


def Init():
    return (bank_of_boat == "E"
            and who_is_on_bank == {i: Cannibals | Missionaries if i == "E" else set() for i in {"E", "W"}})


def IsSafe(S):
    return S.issubset(Cannibals) or Cardinality(S & Cannibals) <= Cardinality(S & Missionaries)


def OtherBank(b):
    return "W" if b == "E" else "E"


def Move(S, b):
    newThisBank = who_is_on_bank[b].difference(S)
    newOtherBank = who_is_on_bank[OtherBank(b)] | S
    return (Cardinality(S) in {1, 2}
            and IsSafe(newThisBank)
            and IsSafe(newOtherBank)
            and bank_of_boat_next == OtherBank(b)
            and who_is_on_bank_next == {i: newThisBank if i == b else newOtherBank for i in {"E", "W"}})


def Next():
    return any(Move(S, bank_of_boat) for S in subsets(who_is_on_bank[bank_of_boat]))


def Solution():
    return who_is_on_bank["E"] != set()
